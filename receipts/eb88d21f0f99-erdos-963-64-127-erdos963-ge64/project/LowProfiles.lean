import Profile
import LowProof
namespace H17Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def lowBlock0 : List Profile := [
  [(1,1),(43,16)],
  [(1,1),(51,16)],
  [(1,2),(43,15)],
  [(1,2),(51,15)],
  [(1,3),(43,14)],
  [(1,3),(51,14)],
  [(1,4),(43,13)],
  [(1,4),(51,13)],
  [(1,5),(43,12)],
  [(1,5),(51,12)],
  [(1,6),(43,11)],
  [(1,6),(51,11)],
  [(1,7),(43,10)],
  [(1,7),(51,10)],
  [(1,8),(43,9)],
  [(1,8),(51,9)],
  [(1,1),(11,8),(43,8)],
  [(1,1),(19,8),(37,8)],
  [(1,1),(21,8),(43,8)],
  [(1,1),(23,8),(35,8)]]
theorem lowBlock0OK : AllSolved lowBlock0 := by
  unfold lowBlock0
  refine addSolved (solveProfile lowW0 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW2 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW3 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW4 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW5 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW6 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW7 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW8 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW9 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW10 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW11 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW12 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW13 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW14 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW15 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW17 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock20 : List Profile := [
  [(1,1),(25,1),(51,15)],
  [(1,1),(25,2),(51,14)],
  [(1,1),(25,3),(51,13)],
  [(1,1),(25,4),(51,12)],
  [(1,1),(25,5),(51,11)],
  [(1,1),(25,6),(51,10)],
  [(1,1),(25,7),(51,9)],
  [(1,1),(25,8),(51,8)],
  [(1,1),(29,8),(57,8)],
  [(1,1),(37,8),(55,8)],
  [(1,1),(41,2),(43,14)],
  [(1,1),(41,3),(43,13)],
  [(1,1),(41,4),(43,12)],
  [(1,1),(43,8),(53,8)],
  [(1,1),(43,8),(57,8)],
  [(1,1),(45,8),(53,8)],
  [(1,1),(49,8),(59,8)],
  [(1,2),(11,7),(43,8)],
  [(1,2),(11,8),(43,7)],
  [(1,2),(19,7),(37,8)]]
theorem lowBlock20OK : AllSolved lowBlock20 := by
  unfold lowBlock20
  refine addSolved (solveProfile lowW20 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW21 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW22 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW23 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW24 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW25 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW26 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW28 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW29 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW30 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW31 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW32 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW33 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW34 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW35 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW36 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW37 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW37 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW38 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock40 : List Profile := [
  [(1,2),(19,8),(37,7)],
  [(1,2),(21,7),(43,8)],
  [(1,2),(21,8),(43,7)],
  [(1,2),(23,7),(35,8)],
  [(1,2),(23,8),(35,7)],
  [(1,2),(25,2),(51,13)],
  [(1,2),(25,3),(51,12)],
  [(1,2),(25,4),(51,11)],
  [(1,2),(25,5),(51,10)],
  [(1,2),(25,6),(51,9)],
  [(1,2),(25,7),(51,8)],
  [(1,2),(25,8),(51,7)],
  [(1,2),(29,7),(57,8)],
  [(1,2),(29,8),(57,7)],
  [(1,2),(37,7),(55,8)],
  [(1,2),(37,8),(55,7)],
  [(1,2),(41,3),(43,12)],
  [(1,2),(41,4),(43,11)],
  [(1,2),(43,7),(53,8)],
  [(1,2),(43,7),(57,8)]]
theorem lowBlock40OK : AllSolved lowBlock40 := by
  unfold lowBlock40
  refine addSolved (solveProfile lowW39 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW40 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW41 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW43 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW44 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW45 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW46 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW47 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW48 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW49 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW50 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW51 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW52 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW53 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW54 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW55 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW56 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW57 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock60 : List Profile := [
  [(1,2),(43,8),(53,7)],
  [(1,2),(43,8),(57,7)],
  [(1,2),(45,7),(53,8)],
  [(1,2),(45,8),(53,7)],
  [(1,2),(49,7),(59,8)],
  [(1,2),(49,8),(59,7)],
  [(1,3),(11,6),(43,8)],
  [(1,3),(11,7),(43,7)],
  [(1,3),(11,8),(43,6)],
  [(1,3),(19,6),(37,8)],
  [(1,3),(19,7),(37,7)],
  [(1,3),(19,8),(37,6)],
  [(1,3),(21,6),(43,8)],
  [(1,3),(21,7),(43,7)],
  [(1,3),(21,8),(43,6)],
  [(1,3),(23,6),(35,8)],
  [(1,3),(23,7),(35,7)],
  [(1,3),(23,8),(35,6)],
  [(1,3),(25,3),(51,11)],
  [(1,3),(25,4),(51,10)]]
theorem lowBlock60OK : AllSolved lowBlock60 := by
  unfold lowBlock60
  refine addSolved (solveProfile lowW58 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW59 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW60 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW60 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW61 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW61 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW62 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW63 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW64 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW65 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW66 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW67 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW68 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW69 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW70 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW71 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW72 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW73 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW74 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW75 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock80 : List Profile := [
  [(1,3),(25,5),(51,9)],
  [(1,3),(25,6),(51,8)],
  [(1,3),(25,7),(51,7)],
  [(1,3),(25,8),(51,6)],
  [(1,3),(29,6),(57,8)],
  [(1,3),(29,7),(57,7)],
  [(1,3),(29,8),(57,6)],
  [(1,3),(37,6),(55,8)],
  [(1,3),(37,7),(55,7)],
  [(1,3),(37,8),(55,6)],
  [(1,3),(41,4),(43,10)],
  [(1,3),(43,6),(53,8)],
  [(1,3),(43,6),(57,8)],
  [(1,3),(43,7),(53,7)],
  [(1,3),(43,7),(57,7)],
  [(1,3),(43,8),(53,6)],
  [(1,3),(43,8),(57,6)],
  [(1,3),(45,6),(53,8)],
  [(1,3),(45,7),(53,7)],
  [(1,3),(45,8),(53,6)]]
theorem lowBlock80OK : AllSolved lowBlock80 := by
  unfold lowBlock80
  refine addSolved (solveProfile lowW76 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW77 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW78 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW79 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW80 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW81 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW82 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW83 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW84 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW85 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW86 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW87 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW88 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW89 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW90 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW91 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW92 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW93 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW94 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW95 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock100 : List Profile := [
  [(1,3),(49,6),(59,8)],
  [(1,3),(49,7),(59,7)],
  [(1,3),(49,8),(59,6)],
  [(1,4),(11,5),(43,8)],
  [(1,4),(11,6),(43,7)],
  [(1,4),(11,7),(43,6)],
  [(1,4),(11,8),(43,5)],
  [(1,4),(19,5),(37,8)],
  [(1,4),(19,6),(37,7)],
  [(1,4),(19,7),(37,6)],
  [(1,4),(19,8),(37,5)],
  [(1,4),(21,5),(43,8)],
  [(1,4),(21,6),(43,7)],
  [(1,4),(21,7),(43,6)],
  [(1,4),(21,8),(43,5)],
  [(1,4),(23,5),(35,8)],
  [(1,4),(23,6),(35,7)],
  [(1,4),(23,7),(35,6)],
  [(1,4),(23,8),(35,5)],
  [(1,4),(25,4),(51,9)]]
theorem lowBlock100OK : AllSolved lowBlock100 := by
  unfold lowBlock100
  refine addSolved (solveProfile lowW96 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW97 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW98 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW99 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW101 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW103 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW104 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW107 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW108 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW109 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW111 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock120 : List Profile := [
  [(1,4),(25,5),(51,8)],
  [(1,4),(25,6),(51,7)],
  [(1,4),(25,7),(51,6)],
  [(1,4),(25,8),(51,5)],
  [(1,4),(29,5),(57,8)],
  [(1,4),(29,6),(57,7)],
  [(1,4),(29,7),(57,6)],
  [(1,4),(29,8),(57,5)],
  [(1,4),(37,5),(55,8)],
  [(1,4),(37,6),(55,7)],
  [(1,4),(37,7),(55,6)],
  [(1,4),(37,8),(55,5)],
  [(1,4),(43,5),(53,8)],
  [(1,4),(43,5),(57,8)],
  [(1,4),(43,6),(53,7)],
  [(1,4),(43,6),(57,7)],
  [(1,4),(43,7),(53,6)],
  [(1,4),(43,7),(57,6)],
  [(1,4),(43,8),(53,5)],
  [(1,4),(43,8),(57,5)]]
theorem lowBlock120OK : AllSolved lowBlock120 := by
  unfold lowBlock120
  refine addSolved (solveProfile lowW112 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW113 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW114 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW115 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW116 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW117 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW118 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW119 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW120 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW121 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW122 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW124 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW125 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW126 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW127 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW126 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW127 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW126 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW127 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock140 : List Profile := [
  [(1,4),(45,5),(53,8)],
  [(1,4),(45,6),(53,7)],
  [(1,4),(45,7),(53,6)],
  [(1,4),(45,8),(53,5)],
  [(1,4),(49,5),(59,8)],
  [(1,4),(49,6),(59,7)],
  [(1,4),(49,7),(59,6)],
  [(1,4),(49,8),(59,5)],
  [(1,1),(3,4),(29,4),(33,8)],
  [(1,1),(3,4),(31,8),(35,4)],
  [(1,1),(3,4),(39,4),(43,8)],
  [(1,1),(3,4),(41,4),(43,8)],
  [(1,1),(3,4),(43,8),(45,4)],
  [(1,1),(3,4),(43,8),(47,4)],
  [(1,1),(3,4),(61,4),(63,8)],
  [(1,1),(3,8),(5,4),(7,4)],
  [(1,1),(3,8),(5,4),(9,4)],
  [(1,1),(3,8),(7,4),(9,4)],
  [(1,1),(3,8),(9,4),(11,4)],
  [(1,1),(3,8),(9,4),(13,4)]]
theorem lowBlock140OK : AllSolved lowBlock140 := by
  unfold lowBlock140
  refine addSolved (solveProfile lowW128 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW136 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW136 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock160 : List Profile := [
  [(1,1),(5,4),(29,4),(33,8)],
  [(1,1),(5,4),(31,8),(35,4)],
  [(1,1),(5,4),(35,4),(41,8)],
  [(1,1),(5,4),(37,4),(41,8)],
  [(1,1),(5,4),(37,4),(43,8)],
  [(1,1),(5,4),(39,4),(43,8)],
  [(1,1),(5,4),(41,8),(45,4)],
  [(1,1),(5,4),(41,8),(47,4)],
  [(1,1),(5,4),(43,8),(47,4)],
  [(1,1),(5,4),(43,8),(49,4)],
  [(1,1),(5,4),(55,4),(61,8)],
  [(1,1),(5,4),(61,4),(63,8)],
  [(1,1),(5,8),(9,4),(15,4)],
  [(1,1),(5,8),(11,4),(15,4)],
  [(1,1),(5,8),(15,4),(19,4)],
  [(1,1),(5,8),(15,4),(21,4)],
  [(1,1),(7,4),(35,4),(43,8)],
  [(1,1),(7,4),(37,4),(43,8)],
  [(1,1),(7,4),(37,4),(45,8)],
  [(1,1),(7,4),(39,4),(45,8)]]
theorem lowBlock160OK : AllSolved lowBlock160 := by
  unfold lowBlock160
  refine addSolved (solveProfile lowW139 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW140 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW141 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW142 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW142 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW143 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW146 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW147 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW149 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW150 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW150 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW151 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock180 : List Profile := [
  [(1,1),(7,4),(43,8),(49,4)],
  [(1,1),(7,4),(43,8),(51,4)],
  [(1,1),(7,4),(45,8),(51,4)],
  [(1,1),(7,4),(45,8),(53,4)],
  [(1,1),(7,4),(55,4),(61,8)],
  [(1,1),(7,8),(13,4),(21,4)],
  [(1,1),(7,8),(15,4),(21,4)],
  [(1,1),(7,8),(21,4),(27,4)],
  [(1,1),(7,8),(21,4),(29,4)],
  [(1,1),(9,4),(33,4),(43,8)],
  [(1,1),(9,4),(35,4),(43,8)],
  [(1,1),(9,4),(43,8),(51,4)],
  [(1,1),(9,4),(43,8),(53,4)],
  [(1,1),(9,4),(49,4),(59,8)],
  [(1,1),(9,8),(17,4),(27,4)],
  [(1,1),(9,8),(19,4),(27,4)],
  [(1,1),(9,8),(27,4),(35,4)],
  [(1,1),(9,8),(27,4),(37,4)],
  [(1,1),(11,4),(23,4),(35,8)],
  [(1,1),(11,4),(27,4),(39,8)]]
theorem lowBlock180OK : AllSolved lowBlock180 := by
  unfold lowBlock180
  refine addSolved (solveProfile lowW152 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW152 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW153 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW153 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW154 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW156 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW157 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW158 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW158 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW161 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW162 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock200 : List Profile := [
  [(1,1),(11,4),(29,4),(39,8)],
  [(1,1),(11,4),(29,8),(41,4)],
  [(1,1),(11,4),(31,4),(43,8)],
  [(1,1),(11,4),(33,4),(43,8)],
  [(1,1),(11,4),(35,8),(59,4)],
  [(1,1),(11,4),(39,8),(49,4)],
  [(1,1),(11,4),(39,8),(51,4)],
  [(1,1),(11,4),(43,8),(53,4)],
  [(1,1),(11,4),(43,8),(55,4)],
  [(1,1),(11,4),(49,4),(59,8)],
  [(1,1),(11,4),(55,4),(61,8)],
  [(1,1),(11,5),(33,3),(43,8)],
  [(1,1),(11,5),(33,4),(43,7)],
  [(1,1),(11,6),(33,2),(43,8)],
  [(1,1),(11,6),(33,3),(43,7)],
  [(1,1),(11,6),(33,4),(43,6)],
  [(1,1),(11,7),(33,1),(43,8)],
  [(1,1),(11,7),(33,2),(43,7)],
  [(1,1),(11,7),(33,3),(43,6)],
  [(1,1),(11,7),(33,4),(43,5)]]
theorem lowBlock200OK : AllSolved lowBlock200 := by
  unfold lowBlock200
  refine addSolved (solveProfile lowW163 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW165 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW167 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW168 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW168 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW169 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW169 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW170 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW171 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW172 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW173 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW174 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW174 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW174 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW175 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW176 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW176 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW176 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock220 : List Profile := [
  [(1,1),(11,8),(21,4),(33,4)],
  [(1,1),(11,8),(21,4),(43,4)],
  [(1,1),(11,8),(23,4),(33,4)],
  [(1,1),(11,8),(33,1),(43,7)],
  [(1,1),(11,8),(33,2),(43,6)],
  [(1,1),(11,8),(33,3),(43,5)],
  [(1,1),(11,8),(33,4),(43,4)],
  [(1,1),(11,8),(33,4),(45,4)],
  [(1,1),(13,1),(43,7),(57,8)],
  [(1,1),(13,1),(43,8),(57,7)],
  [(1,1),(13,2),(43,6),(57,8)],
  [(1,1),(13,2),(43,7),(57,7)],
  [(1,1),(13,2),(43,8),(57,6)],
  [(1,1),(13,3),(43,5),(57,8)],
  [(1,1),(13,3),(43,6),(57,7)],
  [(1,1),(13,3),(43,7),(57,6)],
  [(1,1),(13,3),(43,8),(57,5)],
  [(1,1),(13,4),(23,4),(35,8)],
  [(1,1),(13,4),(29,4),(43,8)],
  [(1,1),(13,4),(29,8),(41,4)]]
theorem lowBlock220OK : AllSolved lowBlock220 := by
  unfold lowBlock220
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW177 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW178 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW182 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW183 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW186 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW188 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock240 : List Profile := [
  [(1,1),(13,4),(31,4),(43,8)],
  [(1,1),(13,4),(33,4),(47,8)],
  [(1,1),(13,4),(35,4),(47,8)],
  [(1,1),(13,4),(43,4),(57,8)],
  [(1,1),(13,4),(43,5),(57,7)],
  [(1,1),(13,4),(43,6),(57,6)],
  [(1,1),(13,4),(43,7),(57,5)],
  [(1,1),(13,4),(43,8),(55,4)],
  [(1,1),(13,4),(43,8),(57,4)],
  [(1,1),(13,4),(47,8),(59,4)],
  [(1,1),(13,4),(47,8),(61,4)],
  [(1,1),(13,4),(55,4),(61,8)],
  [(1,1),(13,8),(25,4),(39,4)],
  [(1,1),(13,8),(25,4),(51,4)],
  [(1,1),(13,8),(27,4),(39,4)],
  [(1,1),(13,8),(39,4),(51,4)],
  [(1,1),(13,8),(39,4),(53,4)],
  [(1,1),(15,1),(43,7),(57,8)],
  [(1,1),(15,1),(43,8),(57,7)],
  [(1,1),(15,2),(43,6),(57,8)]]
theorem lowBlock240OK : AllSolved lowBlock240 := by
  unfold lowBlock240
  refine addSolved (solveProfile lowW189 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW191 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW192 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW193 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW194 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW194 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW194 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW194 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW195 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW195 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW196 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW198 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW199 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW200 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock260 : List Profile := [
  [(1,1),(15,2),(43,7),(57,7)],
  [(1,1),(15,2),(43,8),(57,6)],
  [(1,1),(15,3),(43,5),(57,8)],
  [(1,1),(15,3),(43,6),(57,7)],
  [(1,1),(15,3),(43,7),(57,6)],
  [(1,1),(15,3),(43,8),(57,5)],
  [(1,1),(15,4),(27,4),(43,8)],
  [(1,1),(15,4),(29,4),(43,8)],
  [(1,1),(15,4),(29,4),(57,8)],
  [(1,1),(15,4),(43,4),(57,8)],
  [(1,1),(15,4),(43,5),(57,7)],
  [(1,1),(15,4),(43,6),(57,6)],
  [(1,1),(15,4),(43,7),(57,5)],
  [(1,1),(15,4),(43,8),(57,4)],
  [(1,1),(15,4),(43,8),(59,4)],
  [(1,1),(15,8),(29,4),(45,4)],
  [(1,1),(15,8),(31,4),(45,4)],
  [(1,1),(15,8),(45,4),(59,4)],
  [(1,1),(15,8),(45,4),(61,4)],
  [(1,1),(17,2),(37,6),(55,8)]]
theorem lowBlock260OK : AllSolved lowBlock260 := by
  unfold lowBlock260
  refine addSolved (solveProfile lowW201 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW202 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW203 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW204 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW205 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW206 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW207 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW208 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW210 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW211 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW214 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock280 : List Profile := [
  [(1,1),(17,2),(37,7),(55,7)],
  [(1,1),(17,2),(37,8),(55,6)],
  [(1,1),(17,3),(37,5),(55,8)],
  [(1,1),(17,3),(37,6),(55,7)],
  [(1,1),(17,3),(37,7),(55,6)],
  [(1,1),(17,3),(37,8),(55,5)],
  [(1,1),(17,4),(19,4),(37,8)],
  [(1,1),(17,4),(21,4),(37,8)],
  [(1,1),(17,4),(25,4),(43,8)],
  [(1,1),(17,4),(27,4),(43,8)],
  [(1,1),(17,4),(37,4),(55,8)],
  [(1,1),(17,4),(37,5),(55,7)],
  [(1,1),(17,4),(37,6),(55,6)],
  [(1,1),(17,4),(37,7),(55,5)],
  [(1,1),(17,4),(37,8),(53,4)],
  [(1,1),(17,4),(37,8),(55,4)],
  [(1,1),(17,4),(43,8),(59,4)],
  [(1,1),(17,4),(43,8),(61,4)],
  [(1,1),(17,8),(33,4),(51,4)],
  [(1,1),(17,8),(35,4),(51,4)]]
theorem lowBlock280OK : AllSolved lowBlock280 := by
  unfold lowBlock280
  refine addSolved (solveProfile lowW215 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW216 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW217 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW218 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW219 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW220 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW221 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW222 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW223 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW224 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW225 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW226 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW227 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW227 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW227 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW227 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW228 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW228 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW229 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock300 : List Profile := [
  [(1,1),(17,8),(51,4),(59,4)],
  [(1,1),(17,8),(51,4),(61,4)],
  [(1,1),(19,1),(37,7),(55,8)],
  [(1,1),(19,1),(37,8),(55,7)],
  [(1,1),(19,1),(49,7),(59,8)],
  [(1,1),(19,1),(49,8),(59,7)],
  [(1,1),(19,2),(37,6),(55,8)],
  [(1,1),(19,2),(37,7),(55,7)],
  [(1,1),(19,2),(37,8),(55,6)],
  [(1,1),(19,2),(49,6),(59,8)],
  [(1,1),(19,2),(49,7),(59,7)],
  [(1,1),(19,2),(49,8),(59,6)],
  [(1,1),(19,3),(37,5),(55,8)],
  [(1,1),(19,3),(37,6),(55,7)],
  [(1,1),(19,3),(37,7),(55,6)],
  [(1,1),(19,3),(37,8),(55,5)],
  [(1,1),(19,3),(49,5),(59,8)],
  [(1,1),(19,3),(49,6),(59,7)],
  [(1,1),(19,3),(49,7),(59,6)],
  [(1,1),(19,3),(49,8),(59,5)]]
theorem lowBlock300OK : AllSolved lowBlock300 := by
  unfold lowBlock300
  refine addSolved (solveProfile lowW229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW230 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW231 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW232 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW233 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW234 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW235 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW236 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW237 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW238 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW239 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW240 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW241 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW242 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW243 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW244 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW245 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW246 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW247 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock320 : List Profile := [
  [(1,1),(19,4),(23,4),(43,8)],
  [(1,1),(19,4),(25,4),(43,8)],
  [(1,1),(19,4),(27,8),(47,4)],
  [(1,1),(19,4),(29,4),(49,8)],
  [(1,1),(19,4),(31,4),(49,8)],
  [(1,1),(19,4),(37,4),(55,8)],
  [(1,1),(19,4),(37,5),(55,7)],
  [(1,1),(19,4),(37,6),(55,6)],
  [(1,1),(19,4),(37,7),(55,5)],
  [(1,1),(19,4),(37,8),(55,4)],
  [(1,1),(19,4),(43,8),(61,4)],
  [(1,1),(19,4),(43,8),(63,4)],
  [(1,1),(19,4),(49,4),(59,8)],
  [(1,1),(19,4),(49,5),(59,7)],
  [(1,1),(19,4),(49,6),(59,6)],
  [(1,1),(19,4),(49,7),(59,5)],
  [(1,1),(19,4),(49,8),(59,4)],
  [(1,1),(19,4),(49,8),(61,4)],
  [(1,1),(19,8),(37,4),(57,4)],
  [(1,1),(19,8),(39,4),(57,4)]]
theorem lowBlock320OK : AllSolved lowBlock320 := by
  unfold lowBlock320
  refine addSolved (solveProfile lowW248 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW249 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW250 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW251 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW252 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW253 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW254 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW254 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW255 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW256 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW257 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW257 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW258 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW259 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW260 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW260 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW260 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW260 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW17 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW17 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock340 : List Profile := [
  [(1,1),(19,8),(51,4),(57,4)],
  [(1,1),(19,8),(53,4),(57,4)],
  [(1,1),(21,4),(23,4),(43,8)],
  [(1,1),(21,4),(27,8),(47,4)],
  [(1,1),(21,4),(31,4),(53,8)],
  [(1,1),(21,4),(43,4),(53,8)],
  [(1,1),(21,4),(43,8),(63,4)],
  [(1,1),(21,4),(49,4),(59,8)],
  [(1,1),(21,5),(43,7),(63,4)],
  [(1,1),(21,5),(43,8),(63,3)],
  [(1,1),(21,6),(43,6),(63,4)],
  [(1,1),(21,6),(43,7),(63,3)],
  [(1,1),(21,6),(43,8),(63,2)],
  [(1,1),(21,7),(43,5),(63,4)],
  [(1,1),(21,7),(43,6),(63,3)],
  [(1,1),(21,7),(43,7),(63,2)],
  [(1,1),(21,7),(43,8),(63,1)],
  [(1,1),(21,8),(41,4),(63,4)],
  [(1,1),(21,8),(43,4),(63,4)],
  [(1,1),(21,8),(43,5),(63,3)]]
theorem lowBlock340OK : AllSolved lowBlock340 := by
  unfold lowBlock340
  refine addSolved (solveProfile lowW17 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW17 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW261 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW262 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW263 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW264 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW265 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW266 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW267 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW268 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW269 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW270 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW270 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW271 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW271 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW271 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW271 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock360 : List Profile := [
  [(1,1),(21,8),(43,6),(63,2)],
  [(1,1),(21,8),(45,4),(63,4)],
  [(1,1),(23,4),(31,4),(53,8)],
  [(1,1),(23,4),(35,8),(57,4)],
  [(1,1),(23,4),(35,8),(59,4)],
  [(1,1),(23,4),(43,8),(61,4)],
  [(1,1),(23,4),(43,8),(63,4)],
  [(1,1),(23,5),(35,7),(59,4)],
  [(1,1),(23,5),(35,8),(59,3)],
  [(1,1),(23,6),(35,6),(59,4)],
  [(1,1),(23,6),(35,7),(59,3)],
  [(1,1),(23,6),(35,8),(59,2)],
  [(1,1),(23,7),(35,5),(59,4)],
  [(1,1),(23,7),(35,6),(59,3)],
  [(1,1),(23,7),(35,7),(59,2)],
  [(1,1),(23,8),(35,4),(47,4)],
  [(1,1),(23,8),(35,4),(59,4)],
  [(1,1),(23,8),(35,5),(59,3)],
  [(1,1),(23,8),(35,6),(59,2)],
  [(1,1),(23,8),(37,4),(59,4)]]
theorem lowBlock360OK : AllSolved lowBlock360 := by
  unfold lowBlock360
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW272 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW273 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW273 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW274 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW274 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW275 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW275 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW276 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW276 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW276 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW277 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW277 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW277 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock380 : List Profile := [
  [(1,1),(23,8),(45,4),(59,4)],
  [(1,1),(23,8),(47,4),(59,4)],
  [(1,1),(25,4),(27,4),(51,8)],
  [(1,1),(25,4),(43,8),(59,4)],
  [(1,1),(25,4),(43,8),(61,4)],
  [(1,1),(25,4),(51,8),(53,4)],
  [(1,1),(25,5),(27,3),(51,8)],
  [(1,1),(25,5),(27,4),(51,7)],
  [(1,1),(25,5),(51,7),(53,4)],
  [(1,1),(25,5),(51,8),(53,3)],
  [(1,1),(25,6),(27,2),(51,8)],
  [(1,1),(25,6),(27,3),(51,7)],
  [(1,1),(25,6),(27,4),(51,6)],
  [(1,1),(25,6),(51,6),(53,4)],
  [(1,1),(25,6),(51,7),(53,3)],
  [(1,1),(25,6),(51,8),(53,2)],
  [(1,1),(25,7),(27,2),(51,7)],
  [(1,1),(25,7),(27,3),(51,6)],
  [(1,1),(25,7),(27,4),(51,5)],
  [(1,1),(25,7),(51,5),(53,4)]]
theorem lowBlock380OK : AllSolved lowBlock380 := by
  unfold lowBlock380
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW278 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW279 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW279 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW280 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW281 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW281 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW282 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW283 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW284 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW284 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW284 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW25 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW25 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW25 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW285 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW285 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW285 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW26 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock400 : List Profile := [
  [(1,1),(25,7),(51,6),(53,3)],
  [(1,1),(25,7),(51,7),(53,2)],
  [(1,1),(25,7),(51,8),(53,1)],
  [(1,1),(25,8),(27,2),(51,6)],
  [(1,1),(25,8),(27,3),(51,5)],
  [(1,1),(25,8),(27,4),(51,4)],
  [(1,1),(25,8),(27,4),(53,4)],
  [(1,1),(25,8),(29,4),(53,4)],
  [(1,1),(25,8),(49,4),(53,4)],
  [(1,1),(25,8),(51,4),(53,4)],
  [(1,1),(25,8),(51,5),(53,3)],
  [(1,1),(25,8),(51,6),(53,2)],
  [(1,1),(25,8),(51,7),(53,1)],
  [(1,1),(27,2),(43,6),(57,8)],
  [(1,1),(27,2),(43,7),(57,7)],
  [(1,1),(27,2),(43,8),(57,6)],
  [(1,1),(27,3),(43,5),(57,8)],
  [(1,1),(27,3),(43,6),(57,7)],
  [(1,1),(27,3),(43,7),(57,6)],
  [(1,1),(27,3),(43,8),(57,5)]]
theorem lowBlock400OK : AllSolved lowBlock400 := by
  unfold lowBlock400
  refine addSolved (solveProfile lowW26 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW26 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW26 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW286 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW287 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW288 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW289 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW290 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW291 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW292 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock420 : List Profile := [
  [(1,1),(27,4),(43,4),(57,8)],
  [(1,1),(27,4),(43,5),(57,7)],
  [(1,1),(27,4),(43,6),(57,6)],
  [(1,1),(27,4),(43,7),(57,5)],
  [(1,1),(27,4),(43,8),(57,4)],
  [(1,1),(27,4),(43,8),(59,4)],
  [(1,1),(27,8),(47,4),(53,4)],
  [(1,1),(27,8),(47,4),(55,4)],
  [(1,1),(29,2),(43,6),(57,8)],
  [(1,1),(29,2),(43,7),(57,7)],
  [(1,1),(29,2),(43,8),(57,6)],
  [(1,1),(29,3),(43,5),(57,8)],
  [(1,1),(29,3),(43,6),(57,7)],
  [(1,1),(29,3),(43,7),(57,6)],
  [(1,1),(29,3),(43,8),(57,5)],
  [(1,1),(29,4),(33,8),(61,4)],
  [(1,1),(29,4),(33,8),(63,4)],
  [(1,1),(29,4),(39,8),(49,4)],
  [(1,1),(29,4),(43,4),(57,8)],
  [(1,1),(29,4),(43,5),(57,7)]]
theorem lowBlock420OK : AllSolved lowBlock420 := by
  unfold lowBlock420
  refine addSolved (solveProfile lowW293 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW294 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW295 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW295 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW295 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW295 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW296 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW296 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW297 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW298 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW299 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW300 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW301 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW302 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW303 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW304 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW304 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW305 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW306 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW307 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock440 : List Profile := [
  [(1,1),(29,4),(43,6),(57,6)],
  [(1,1),(29,4),(43,7),(57,5)],
  [(1,1),(29,4),(43,8),(55,4)],
  [(1,1),(29,4),(43,8),(57,4)],
  [(1,1),(29,4),(49,8),(59,4)],
  [(1,1),(29,8),(41,4),(57,4)],
  [(1,1),(29,8),(41,4),(59,4)],
  [(1,1),(31,2),(43,6),(53,8)],
  [(1,1),(31,2),(43,7),(53,7)],
  [(1,1),(31,2),(43,8),(53,6)],
  [(1,1),(31,3),(43,5),(53,8)],
  [(1,1),(31,3),(43,6),(53,7)],
  [(1,1),(31,3),(43,7),(53,6)],
  [(1,1),(31,3),(43,8),(53,5)],
  [(1,1),(31,4),(43,4),(53,8)],
  [(1,1),(31,4),(43,5),(53,7)],
  [(1,1),(31,4),(43,6),(53,6)],
  [(1,1),(31,4),(43,7),(53,5)],
  [(1,1),(31,4),(43,8),(53,4)],
  [(1,1),(31,4),(43,8),(55,4)]]
theorem lowBlock440OK : AllSolved lowBlock440 := by
  unfold lowBlock440
  refine addSolved (solveProfile lowW308 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW308 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW308 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW308 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW309 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW28 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW28 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW310 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW311 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW312 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW313 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW314 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW315 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW316 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW317 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW318 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW319 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW319 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW319 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW319 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock460 : List Profile := [
  [(1,1),(31,4),(45,4),(53,8)],
  [(1,1),(31,8),(35,4),(61,4)],
  [(1,1),(31,8),(35,4),(63,4)],
  [(1,1),(33,4),(43,8),(51,4)],
  [(1,1),(33,4),(43,8),(53,4)],
  [(1,1),(35,4),(37,4),(55,8)],
  [(1,1),(35,4),(43,8),(49,4)],
  [(1,1),(35,4),(43,8),(51,4)],
  [(1,1),(37,4),(43,8),(47,4)],
  [(1,1),(37,4),(43,8),(49,4)],
  [(1,1),(39,4),(43,8),(45,4)],
  [(1,1),(39,4),(43,8),(47,4)],
  [(1,1),(41,4),(43,8),(45,4)],
  [(1,2),(3,3),(29,4),(33,8)],
  [(1,2),(3,3),(31,8),(35,4)],
  [(1,2),(3,3),(39,4),(43,8)],
  [(1,2),(3,3),(41,4),(43,8)],
  [(1,2),(3,3),(43,8),(45,4)],
  [(1,2),(3,3),(43,8),(47,4)],
  [(1,2),(3,3),(61,4),(63,8)]]
theorem lowBlock460OK : AllSolved lowBlock460 := by
  unfold lowBlock460
  refine addSolved (solveProfile lowW320 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW321 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW321 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW322 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW322 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW323 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW324 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW324 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW325 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW325 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW326 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW326 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW327 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW328 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW329 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW330 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW331 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW332 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW332 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW333 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock480 : List Profile := [
  [(1,2),(3,4),(29,3),(33,8)],
  [(1,2),(3,4),(29,4),(33,7)],
  [(1,2),(3,4),(31,7),(35,4)],
  [(1,2),(3,4),(31,8),(35,3)],
  [(1,2),(3,4),(39,3),(43,8)],
  [(1,2),(3,4),(39,4),(43,7)],
  [(1,2),(3,4),(41,3),(43,8)],
  [(1,2),(3,4),(41,4),(43,7)],
  [(1,2),(3,4),(43,7),(45,4)],
  [(1,2),(3,4),(43,7),(47,4)],
  [(1,2),(3,4),(43,8),(45,3)],
  [(1,2),(3,4),(43,8),(47,3)],
  [(1,2),(3,4),(61,3),(63,8)],
  [(1,2),(3,4),(61,4),(63,7)],
  [(1,2),(3,7),(5,4),(7,4)],
  [(1,2),(3,7),(5,4),(9,4)],
  [(1,2),(3,7),(7,4),(9,4)],
  [(1,2),(3,7),(9,4),(11,4)],
  [(1,2),(3,7),(9,4),(13,4)],
  [(1,2),(3,8),(5,3),(7,4)]]
theorem lowBlock480OK : AllSolved lowBlock480 := by
  unfold lowBlock480
  refine addSolved (solveProfile lowW334 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW335 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW336 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW337 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW338 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW339 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW340 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW341 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW342 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW342 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW343 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW343 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW344 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW345 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW346 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW347 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW346 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW347 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW347 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW348 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock500 : List Profile := [
  [(1,2),(3,8),(5,3),(9,4)],
  [(1,2),(3,8),(5,4),(7,3)],
  [(1,2),(3,8),(5,4),(9,3)],
  [(1,2),(3,8),(7,3),(9,4)],
  [(1,2),(3,8),(7,4),(9,3)],
  [(1,2),(3,8),(9,3),(11,4)],
  [(1,2),(3,8),(9,3),(13,4)],
  [(1,2),(3,8),(9,4),(11,3)],
  [(1,2),(3,8),(9,4),(13,3)],
  [(1,2),(5,3),(29,4),(33,8)],
  [(1,2),(5,3),(31,8),(35,4)],
  [(1,2),(5,3),(35,4),(41,8)],
  [(1,2),(5,3),(37,4),(41,8)],
  [(1,2),(5,3),(37,4),(43,8)],
  [(1,2),(5,3),(39,4),(43,8)],
  [(1,2),(5,3),(41,8),(45,4)],
  [(1,2),(5,3),(41,8),(47,4)],
  [(1,2),(5,3),(43,8),(47,4)],
  [(1,2),(5,3),(43,8),(49,4)],
  [(1,2),(5,3),(55,4),(61,8)]]
theorem lowBlock500OK : AllSolved lowBlock500 := by
  unfold lowBlock500
  refine addSolved (solveProfile lowW349 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW350 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW350 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW348 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW348 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW349 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW349 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW349 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW349 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW351 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW352 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW353 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW354 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW355 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW356 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW357 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW357 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW358 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW358 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW359 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock520 : List Profile := [
  [(1,2),(5,3),(61,4),(63,8)],
  [(1,2),(5,4),(29,3),(33,8)],
  [(1,2),(5,4),(29,4),(33,7)],
  [(1,2),(5,4),(31,7),(35,4)],
  [(1,2),(5,4),(31,8),(35,3)],
  [(1,2),(5,4),(35,3),(41,8)],
  [(1,2),(5,4),(35,4),(41,7)],
  [(1,2),(5,4),(37,3),(41,8)],
  [(1,2),(5,4),(37,3),(43,8)],
  [(1,2),(5,4),(37,4),(41,7)],
  [(1,2),(5,4),(37,4),(43,7)],
  [(1,2),(5,4),(39,3),(43,8)],
  [(1,2),(5,4),(39,4),(43,7)],
  [(1,2),(5,4),(41,7),(45,4)],
  [(1,2),(5,4),(41,7),(47,4)],
  [(1,2),(5,4),(41,8),(45,3)],
  [(1,2),(5,4),(41,8),(47,3)],
  [(1,2),(5,4),(43,7),(47,4)],
  [(1,2),(5,4),(43,7),(49,4)],
  [(1,2),(5,4),(43,8),(47,3)]]
theorem lowBlock520OK : AllSolved lowBlock520 := by
  unfold lowBlock520
  refine addSolved (solveProfile lowW360 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW361 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW361 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW362 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW363 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW364 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW364 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW365 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW366 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW365 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW366 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW367 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW367 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW368 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW368 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW369 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW369 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW370 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW370 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW371 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock540 : List Profile := [
  [(1,2),(5,4),(43,8),(49,3)],
  [(1,2),(5,4),(55,3),(61,8)],
  [(1,2),(5,4),(55,4),(61,7)],
  [(1,2),(5,4),(61,3),(63,8)],
  [(1,2),(5,4),(61,4),(63,7)],
  [(1,2),(5,7),(9,4),(15,4)],
  [(1,2),(5,7),(11,4),(15,4)],
  [(1,2),(5,7),(15,4),(19,4)],
  [(1,2),(5,7),(15,4),(21,4)],
  [(1,2),(5,8),(9,3),(15,4)],
  [(1,2),(5,8),(9,4),(15,3)],
  [(1,2),(5,8),(11,3),(15,4)],
  [(1,2),(5,8),(11,4),(15,3)],
  [(1,2),(5,8),(15,3),(19,4)],
  [(1,2),(5,8),(15,3),(21,4)],
  [(1,2),(5,8),(15,4),(19,3)],
  [(1,2),(5,8),(15,4),(21,3)],
  [(1,2),(7,3),(35,4),(43,8)],
  [(1,2),(7,3),(37,4),(43,8)],
  [(1,2),(7,3),(37,4),(45,8)]]
theorem lowBlock540OK : AllSolved lowBlock540 := by
  unfold lowBlock540
  refine addSolved (solveProfile lowW371 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW372 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW373 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW374 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW375 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW376 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW377 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW378 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW378 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW379 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW379 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW380 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW380 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW381 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW381 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW381 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW381 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW382 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW383 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW384 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock560 : List Profile := [
  [(1,2),(7,3),(39,4),(45,8)],
  [(1,2),(7,3),(43,8),(49,4)],
  [(1,2),(7,3),(43,8),(51,4)],
  [(1,2),(7,3),(45,8),(51,4)],
  [(1,2),(7,3),(45,8),(53,4)],
  [(1,2),(7,3),(55,4),(61,8)],
  [(1,2),(7,4),(35,3),(43,8)],
  [(1,2),(7,4),(35,4),(43,7)],
  [(1,2),(7,4),(37,3),(43,8)],
  [(1,2),(7,4),(37,3),(45,8)],
  [(1,2),(7,4),(37,4),(43,7)],
  [(1,2),(7,4),(37,4),(45,7)],
  [(1,2),(7,4),(39,3),(45,8)],
  [(1,2),(7,4),(39,4),(45,7)],
  [(1,2),(7,4),(43,7),(49,4)],
  [(1,2),(7,4),(43,7),(51,4)],
  [(1,2),(7,4),(43,8),(49,3)],
  [(1,2),(7,4),(43,8),(51,3)],
  [(1,2),(7,4),(45,7),(51,4)],
  [(1,2),(7,4),(45,7),(53,4)]]
theorem lowBlock560OK : AllSolved lowBlock560 := by
  unfold lowBlock560
  refine addSolved (solveProfile lowW385 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW386 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW386 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW387 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW387 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW388 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW389 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW389 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW390 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW391 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW390 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW391 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW392 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW392 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW393 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW393 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW394 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW394 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW395 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW395 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock580 : List Profile := [
  [(1,2),(7,4),(45,8),(51,3)],
  [(1,2),(7,4),(45,8),(53,3)],
  [(1,2),(7,4),(55,3),(61,8)],
  [(1,2),(7,4),(55,4),(61,7)],
  [(1,2),(7,7),(13,4),(21,4)],
  [(1,2),(7,7),(15,4),(21,4)],
  [(1,2),(7,7),(21,4),(27,4)],
  [(1,2),(7,7),(21,4),(29,4)],
  [(1,2),(7,8),(13,3),(21,4)],
  [(1,2),(7,8),(13,4),(21,3)],
  [(1,2),(7,8),(15,3),(21,4)],
  [(1,2),(7,8),(15,4),(21,3)],
  [(1,2),(7,8),(21,3),(27,4)],
  [(1,2),(7,8),(21,3),(29,4)],
  [(1,2),(7,8),(21,4),(27,3)],
  [(1,2),(7,8),(21,4),(29,3)],
  [(1,2),(9,3),(33,4),(43,8)],
  [(1,2),(9,3),(35,4),(43,8)],
  [(1,2),(9,3),(43,8),(51,4)],
  [(1,2),(9,3),(43,8),(53,4)]]
theorem lowBlock580OK : AllSolved lowBlock580 := by
  unfold lowBlock580
  refine addSolved (solveProfile lowW396 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW396 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW397 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW398 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW399 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW400 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW401 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW401 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW402 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW402 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW406 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW407 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW407 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock600 : List Profile := [
  [(1,2),(9,3),(49,4),(59,8)],
  [(1,2),(9,4),(33,3),(43,8)],
  [(1,2),(9,4),(33,4),(43,7)],
  [(1,2),(9,4),(35,3),(43,8)],
  [(1,2),(9,4),(35,4),(43,7)],
  [(1,2),(9,4),(43,7),(51,4)],
  [(1,2),(9,4),(43,7),(53,4)],
  [(1,2),(9,4),(43,8),(51,3)],
  [(1,2),(9,4),(43,8),(53,3)],
  [(1,2),(9,4),(49,3),(59,8)],
  [(1,2),(9,4),(49,4),(59,7)],
  [(1,2),(9,7),(17,4),(27,4)],
  [(1,2),(9,7),(19,4),(27,4)],
  [(1,2),(9,7),(27,4),(35,4)],
  [(1,2),(9,7),(27,4),(37,4)],
  [(1,2),(9,8),(17,3),(27,4)],
  [(1,2),(9,8),(17,4),(27,3)],
  [(1,2),(9,8),(19,3),(27,4)],
  [(1,2),(9,8),(19,4),(27,3)],
  [(1,2),(9,8),(27,3),(35,4)]]
theorem lowBlock600OK : AllSolved lowBlock600 := by
  unfold lowBlock600
  refine addSolved (solveProfile lowW408 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW409 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW409 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW410 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW410 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW411 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW411 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW412 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW412 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW414 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW415 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW416 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW417 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW417 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW418 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW418 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW420 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock620 : List Profile := [
  [(1,2),(9,8),(27,3),(37,4)],
  [(1,2),(9,8),(27,4),(35,3)],
  [(1,2),(9,8),(27,4),(37,3)],
  [(1,2),(11,3),(23,4),(35,8)],
  [(1,2),(11,3),(27,4),(39,8)],
  [(1,2),(11,3),(29,4),(39,8)],
  [(1,2),(11,3),(29,8),(41,4)],
  [(1,2),(11,3),(31,4),(43,8)],
  [(1,2),(11,3),(33,4),(43,8)],
  [(1,2),(11,3),(35,8),(59,4)],
  [(1,2),(11,3),(39,8),(49,4)],
  [(1,2),(11,3),(39,8),(51,4)],
  [(1,2),(11,3),(43,8),(53,4)],
  [(1,2),(11,3),(43,8),(55,4)],
  [(1,2),(11,3),(49,4),(59,8)],
  [(1,2),(11,3),(55,4),(61,8)],
  [(1,2),(11,4),(23,3),(35,8)],
  [(1,2),(11,4),(23,4),(35,7)],
  [(1,2),(11,4),(27,3),(39,8)],
  [(1,2),(11,4),(27,4),(39,7)]]
theorem lowBlock620OK : AllSolved lowBlock620 := by
  unfold lowBlock620
  refine addSolved (solveProfile lowW420 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW420 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW420 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW422 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW425 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW426 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW427 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW429 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW429 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW430 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW431 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW433 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock640 : List Profile := [
  [(1,2),(11,4),(29,3),(39,8)],
  [(1,2),(11,4),(29,4),(39,7)],
  [(1,2),(11,4),(29,7),(41,4)],
  [(1,2),(11,4),(29,8),(41,3)],
  [(1,2),(11,4),(31,3),(43,8)],
  [(1,2),(11,4),(31,4),(43,7)],
  [(1,2),(11,4),(33,3),(43,8)],
  [(1,2),(11,4),(33,4),(43,7)],
  [(1,2),(11,4),(35,7),(59,4)],
  [(1,2),(11,4),(35,8),(59,3)],
  [(1,2),(11,4),(39,7),(49,4)],
  [(1,2),(11,4),(39,7),(51,4)],
  [(1,2),(11,4),(39,8),(49,3)],
  [(1,2),(11,4),(39,8),(51,3)],
  [(1,2),(11,4),(43,7),(53,4)],
  [(1,2),(11,4),(43,7),(55,4)],
  [(1,2),(11,4),(43,8),(53,3)],
  [(1,2),(11,4),(43,8),(55,3)],
  [(1,2),(11,4),(49,3),(59,8)],
  [(1,2),(11,4),(49,4),(59,7)]]
theorem lowBlock640OK : AllSolved lowBlock640 := by
  unfold lowBlock640
  refine addSolved (solveProfile lowW434 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW434 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW435 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW436 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW437 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW437 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW438 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW438 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW439 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW440 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW441 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW441 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW443 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW443 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW446 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock660 : List Profile := [
  [(1,2),(11,4),(55,3),(61,8)],
  [(1,2),(11,4),(55,4),(61,7)],
  [(1,2),(11,5),(33,2),(43,8)],
  [(1,2),(11,5),(33,3),(43,7)],
  [(1,2),(11,5),(33,4),(43,6)],
  [(1,2),(11,6),(33,2),(43,7)],
  [(1,2),(11,6),(33,3),(43,6)],
  [(1,2),(11,6),(33,4),(43,5)],
  [(1,2),(11,7),(21,4),(33,4)],
  [(1,2),(11,7),(23,4),(33,4)],
  [(1,2),(11,7),(33,2),(43,6)],
  [(1,2),(11,7),(33,3),(43,5)],
  [(1,2),(11,7),(33,4),(43,4)],
  [(1,2),(11,7),(33,4),(45,4)],
  [(1,2),(11,8),(21,3),(33,4)],
  [(1,2),(11,8),(21,4),(33,3)],
  [(1,2),(11,8),(23,3),(33,4)],
  [(1,2),(11,8),(23,4),(33,3)],
  [(1,2),(11,8),(33,2),(43,5)],
  [(1,2),(11,8),(33,3),(43,4)]]
theorem lowBlock660OK : AllSolved lowBlock660 := by
  unfold lowBlock660
  refine addSolved (solveProfile lowW447 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW447 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW448 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW448 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW450 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW450 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW450 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW453 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW453 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW453 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW453 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW454 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW454 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW455 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW455 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW456 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW456 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock680 : List Profile := [
  [(1,2),(11,8),(33,3),(45,4)],
  [(1,2),(11,8),(33,4),(43,3)],
  [(1,2),(11,8),(33,4),(45,3)],
  [(1,2),(13,2),(43,5),(57,8)],
  [(1,2),(13,2),(43,6),(57,7)],
  [(1,2),(13,2),(43,7),(57,6)],
  [(1,2),(13,2),(43,8),(57,5)],
  [(1,2),(13,3),(23,4),(35,8)],
  [(1,2),(13,3),(29,4),(43,8)],
  [(1,2),(13,3),(29,8),(41,4)],
  [(1,2),(13,3),(31,4),(43,8)],
  [(1,2),(13,3),(33,4),(47,8)],
  [(1,2),(13,3),(35,4),(47,8)],
  [(1,2),(13,3),(43,4),(57,8)],
  [(1,2),(13,3),(43,5),(57,7)],
  [(1,2),(13,3),(43,6),(57,6)],
  [(1,2),(13,3),(43,7),(57,5)],
  [(1,2),(13,3),(43,8),(55,4)],
  [(1,2),(13,3),(43,8),(57,4)],
  [(1,2),(13,3),(47,8),(59,4)]]
theorem lowBlock680OK : AllSolved lowBlock680 := by
  unfold lowBlock680
  refine addSolved (solveProfile lowW456 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW456 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW456 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW457 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW459 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW460 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW461 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW462 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW463 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW464 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW465 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW466 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW467 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW468 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW469 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW470 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW471 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW471 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW472 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock700 : List Profile := [
  [(1,2),(13,3),(47,8),(61,4)],
  [(1,2),(13,3),(55,4),(61,8)],
  [(1,2),(13,4),(23,3),(35,8)],
  [(1,2),(13,4),(23,4),(35,7)],
  [(1,2),(13,4),(29,3),(43,8)],
  [(1,2),(13,4),(29,4),(43,7)],
  [(1,2),(13,4),(29,7),(41,4)],
  [(1,2),(13,4),(29,8),(41,3)],
  [(1,2),(13,4),(31,3),(43,8)],
  [(1,2),(13,4),(31,4),(43,7)],
  [(1,2),(13,4),(33,3),(47,8)],
  [(1,2),(13,4),(33,4),(47,7)],
  [(1,2),(13,4),(35,3),(47,8)],
  [(1,2),(13,4),(35,4),(47,7)],
  [(1,2),(13,4),(43,3),(57,8)],
  [(1,2),(13,4),(43,4),(57,7)],
  [(1,2),(13,4),(43,5),(57,6)],
  [(1,2),(13,4),(43,6),(57,5)],
  [(1,2),(13,4),(43,7),(55,4)],
  [(1,2),(13,4),(43,7),(57,4)]]
theorem lowBlock700OK : AllSolved lowBlock700 := by
  unfold lowBlock700
  refine addSolved (solveProfile lowW472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW473 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW475 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW475 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW476 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW477 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW480 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW480 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW481 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW482 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW483 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW484 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW485 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW485 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock720 : List Profile := [
  [(1,2),(13,4),(43,8),(55,3)],
  [(1,2),(13,4),(43,8),(57,3)],
  [(1,2),(13,4),(47,7),(59,4)],
  [(1,2),(13,4),(47,7),(61,4)],
  [(1,2),(13,4),(47,8),(59,3)],
  [(1,2),(13,4),(47,8),(61,3)],
  [(1,2),(13,4),(55,3),(61,8)],
  [(1,2),(13,4),(55,4),(61,7)],
  [(1,2),(13,7),(25,4),(39,4)],
  [(1,2),(13,7),(25,4),(51,4)],
  [(1,2),(13,7),(27,4),(39,4)],
  [(1,2),(13,7),(39,4),(51,4)],
  [(1,2),(13,7),(39,4),(53,4)],
  [(1,2),(13,8),(25,3),(39,4)],
  [(1,2),(13,8),(25,3),(51,4)],
  [(1,2),(13,8),(25,4),(39,3)],
  [(1,2),(13,8),(25,4),(51,3)],
  [(1,2),(13,8),(27,3),(39,4)],
  [(1,2),(13,8),(27,4),(39,3)],
  [(1,2),(13,8),(39,3),(51,4)]]
theorem lowBlock720OK : AllSolved lowBlock720 := by
  unfold lowBlock720
  refine addSolved (solveProfile lowW486 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW486 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW487 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW487 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW488 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW488 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW489 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW489 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW490 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW490 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW491 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW492 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW492 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW493 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW493 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW493 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW493 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW494 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW494 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW495 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock740 : List Profile := [
  [(1,2),(13,8),(39,3),(53,4)],
  [(1,2),(13,8),(39,4),(51,3)],
  [(1,2),(13,8),(39,4),(53,3)],
  [(1,2),(15,2),(43,5),(57,8)],
  [(1,2),(15,2),(43,6),(57,7)],
  [(1,2),(15,2),(43,7),(57,6)],
  [(1,2),(15,2),(43,8),(57,5)],
  [(1,2),(15,3),(27,4),(43,8)],
  [(1,2),(15,3),(29,4),(43,8)],
  [(1,2),(15,3),(29,4),(57,8)],
  [(1,2),(15,3),(43,4),(57,8)],
  [(1,2),(15,3),(43,5),(57,7)],
  [(1,2),(15,3),(43,6),(57,6)],
  [(1,2),(15,3),(43,7),(57,5)],
  [(1,2),(15,3),(43,8),(57,4)],
  [(1,2),(15,3),(43,8),(59,4)],
  [(1,2),(15,4),(27,3),(43,8)],
  [(1,2),(15,4),(27,4),(43,7)],
  [(1,2),(15,4),(29,3),(43,8)],
  [(1,2),(15,4),(29,3),(57,8)]]
theorem lowBlock740OK : AllSolved lowBlock740 := by
  unfold lowBlock740
  refine addSolved (solveProfile lowW495 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW495 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW495 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW496 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW497 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW498 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW499 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW500 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW501 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW502 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW503 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW504 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW505 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW506 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW507 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW507 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW508 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW508 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW509 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW510 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock760 : List Profile := [
  [(1,2),(15,4),(29,4),(43,7)],
  [(1,2),(15,4),(29,4),(57,7)],
  [(1,2),(15,4),(43,3),(57,8)],
  [(1,2),(15,4),(43,4),(57,7)],
  [(1,2),(15,4),(43,5),(57,6)],
  [(1,2),(15,4),(43,6),(57,5)],
  [(1,2),(15,4),(43,7),(57,4)],
  [(1,2),(15,4),(43,7),(59,4)],
  [(1,2),(15,4),(43,8),(57,3)],
  [(1,2),(15,4),(43,8),(59,3)],
  [(1,2),(15,7),(29,4),(45,4)],
  [(1,2),(15,7),(31,4),(45,4)],
  [(1,2),(15,7),(45,4),(59,4)],
  [(1,2),(15,7),(45,4),(61,4)],
  [(1,2),(15,8),(29,3),(45,4)],
  [(1,2),(15,8),(29,4),(45,3)],
  [(1,2),(15,8),(31,3),(45,4)],
  [(1,2),(15,8),(31,4),(45,3)],
  [(1,2),(15,8),(45,3),(59,4)],
  [(1,2),(15,8),(45,3),(61,4)]]
theorem lowBlock760OK : AllSolved lowBlock760 := by
  unfold lowBlock760
  refine addSolved (solveProfile lowW509 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW510 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW511 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW512 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW513 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW514 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW515 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW515 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW516 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW516 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW517 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW518 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW519 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW519 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW520 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW520 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW521 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW521 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW522 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW522 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock780 : List Profile := [
  [(1,2),(15,8),(45,4),(59,3)],
  [(1,2),(15,8),(45,4),(61,3)],
  [(1,2),(17,3),(19,4),(37,8)],
  [(1,2),(17,3),(21,4),(37,8)],
  [(1,2),(17,3),(25,4),(43,8)],
  [(1,2),(17,3),(27,4),(43,8)],
  [(1,2),(17,3),(37,4),(55,8)],
  [(1,2),(17,3),(37,5),(55,7)],
  [(1,2),(17,3),(37,6),(55,6)],
  [(1,2),(17,3),(37,7),(55,5)],
  [(1,2),(17,3),(37,8),(53,4)],
  [(1,2),(17,3),(37,8),(55,4)],
  [(1,2),(17,3),(43,8),(59,4)],
  [(1,2),(17,3),(43,8),(61,4)],
  [(1,2),(17,4),(19,3),(37,8)],
  [(1,2),(17,4),(19,4),(37,7)],
  [(1,2),(17,4),(21,3),(37,8)],
  [(1,2),(17,4),(21,4),(37,7)],
  [(1,2),(17,4),(25,3),(43,8)],
  [(1,2),(17,4),(25,4),(43,7)]]
theorem lowBlock780OK : AllSolved lowBlock780 := by
  unfold lowBlock780
  refine addSolved (solveProfile lowW522 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW522 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW523 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW524 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW525 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW526 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW527 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW528 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW529 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW530 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW531 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW531 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW532 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW532 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW533 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW534 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW535 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW535 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW536 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW536 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock800 : List Profile := [
  [(1,2),(17,4),(27,3),(43,8)],
  [(1,2),(17,4),(27,4),(43,7)],
  [(1,2),(17,4),(37,3),(55,8)],
  [(1,2),(17,4),(37,4),(55,7)],
  [(1,2),(17,4),(37,5),(55,6)],
  [(1,2),(17,4),(37,6),(55,5)],
  [(1,2),(17,4),(37,7),(53,4)],
  [(1,2),(17,4),(37,7),(55,4)],
  [(1,2),(17,4),(37,8),(53,3)],
  [(1,2),(17,4),(37,8),(55,3)],
  [(1,2),(17,4),(43,7),(59,4)],
  [(1,2),(17,4),(43,7),(61,4)],
  [(1,2),(17,4),(43,8),(59,3)],
  [(1,2),(17,4),(43,8),(61,3)],
  [(1,2),(17,7),(33,4),(51,4)],
  [(1,2),(17,7),(35,4),(51,4)],
  [(1,2),(17,7),(51,4),(59,4)],
  [(1,2),(17,7),(51,4),(61,4)],
  [(1,2),(17,8),(33,3),(51,4)],
  [(1,2),(17,8),(33,4),(51,3)]]
theorem lowBlock800OK : AllSolved lowBlock800 := by
  unfold lowBlock800
  refine addSolved (solveProfile lowW537 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW537 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW538 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW539 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW540 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW541 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW542 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW542 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW543 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW543 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW544 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW544 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW545 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW545 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW546 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW547 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW548 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW548 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW549 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW549 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock820 : List Profile := [
  [(1,2),(17,8),(35,3),(51,4)],
  [(1,2),(17,8),(35,4),(51,3)],
  [(1,2),(17,8),(51,3),(59,4)],
  [(1,2),(17,8),(51,3),(61,4)],
  [(1,2),(17,8),(51,4),(59,3)],
  [(1,2),(17,8),(51,4),(61,3)],
  [(1,2),(19,2),(37,5),(55,8)],
  [(1,2),(19,2),(37,6),(55,7)],
  [(1,2),(19,2),(37,7),(55,6)],
  [(1,2),(19,2),(37,8),(55,5)],
  [(1,2),(19,2),(49,5),(59,8)],
  [(1,2),(19,2),(49,6),(59,7)],
  [(1,2),(19,2),(49,7),(59,6)],
  [(1,2),(19,2),(49,8),(59,5)],
  [(1,2),(19,3),(23,4),(43,8)],
  [(1,2),(19,3),(25,4),(43,8)],
  [(1,2),(19,3),(27,8),(47,4)],
  [(1,2),(19,3),(29,4),(49,8)],
  [(1,2),(19,3),(31,4),(49,8)],
  [(1,2),(19,3),(37,4),(55,8)]]
theorem lowBlock820OK : AllSolved lowBlock820 := by
  unfold lowBlock820
  refine addSolved (solveProfile lowW550 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW550 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW551 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW551 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW551 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW551 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW552 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW553 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW554 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW554 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW555 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW556 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW557 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW558 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW559 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW560 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW561 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW562 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW563 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW564 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock840 : List Profile := [
  [(1,2),(19,3),(37,5),(55,7)],
  [(1,2),(19,3),(37,6),(55,6)],
  [(1,2),(19,3),(37,7),(55,5)],
  [(1,2),(19,3),(37,8),(55,4)],
  [(1,2),(19,3),(43,8),(61,4)],
  [(1,2),(19,3),(43,8),(63,4)],
  [(1,2),(19,3),(49,4),(59,8)],
  [(1,2),(19,3),(49,5),(59,7)],
  [(1,2),(19,3),(49,6),(59,6)],
  [(1,2),(19,3),(49,7),(59,5)],
  [(1,2),(19,3),(49,8),(59,4)],
  [(1,2),(19,3),(49,8),(61,4)],
  [(1,2),(19,4),(23,3),(43,8)],
  [(1,2),(19,4),(23,4),(43,7)],
  [(1,2),(19,4),(25,3),(43,8)],
  [(1,2),(19,4),(25,4),(43,7)],
  [(1,2),(19,4),(27,7),(47,4)],
  [(1,2),(19,4),(27,8),(47,3)],
  [(1,2),(19,4),(29,3),(49,8)],
  [(1,2),(19,4),(29,4),(49,7)]]
theorem lowBlock840OK : AllSolved lowBlock840 := by
  unfold lowBlock840
  refine addSolved (solveProfile lowW565 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW566 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW567 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW568 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW569 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW569 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW570 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW571 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW572 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW573 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW574 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW574 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW575 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW575 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW576 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW576 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW577 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW578 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW579 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW579 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock860 : List Profile := [
  [(1,2),(19,4),(31,3),(49,8)],
  [(1,2),(19,4),(31,4),(49,7)],
  [(1,2),(19,4),(37,3),(55,8)],
  [(1,2),(19,4),(37,4),(55,7)],
  [(1,2),(19,4),(37,5),(55,6)],
  [(1,2),(19,4),(37,6),(55,5)],
  [(1,2),(19,4),(37,7),(55,4)],
  [(1,2),(19,4),(37,8),(55,3)],
  [(1,2),(19,4),(43,7),(61,4)],
  [(1,2),(19,4),(43,7),(63,4)],
  [(1,2),(19,4),(43,8),(61,3)],
  [(1,2),(19,4),(43,8),(63,3)],
  [(1,2),(19,4),(49,3),(59,8)],
  [(1,2),(19,4),(49,4),(59,7)],
  [(1,2),(19,4),(49,5),(59,6)],
  [(1,2),(19,4),(49,6),(59,5)],
  [(1,2),(19,4),(49,7),(59,4)],
  [(1,2),(19,4),(49,7),(61,4)],
  [(1,2),(19,4),(49,8),(59,3)],
  [(1,2),(19,4),(49,8),(61,3)]]
theorem lowBlock860OK : AllSolved lowBlock860 := by
  unfold lowBlock860
  refine addSolved (solveProfile lowW580 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW580 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW581 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW582 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW583 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW584 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW585 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW586 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW587 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW587 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW588 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW588 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW589 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW589 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW590 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW591 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW592 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW592 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW593 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW593 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock880 : List Profile := [
  [(1,2),(19,7),(37,4),(57,4)],
  [(1,2),(19,7),(39,4),(57,4)],
  [(1,2),(19,7),(51,4),(57,4)],
  [(1,2),(19,7),(53,4),(57,4)],
  [(1,2),(19,8),(37,3),(57,4)],
  [(1,2),(19,8),(37,4),(57,3)],
  [(1,2),(19,8),(39,3),(57,4)],
  [(1,2),(19,8),(39,4),(57,3)],
  [(1,2),(19,8),(51,3),(57,4)],
  [(1,2),(19,8),(51,4),(57,3)],
  [(1,2),(19,8),(53,3),(57,4)],
  [(1,2),(19,8),(53,4),(57,3)],
  [(1,2),(21,3),(23,4),(43,8)],
  [(1,2),(21,3),(27,8),(47,4)],
  [(1,2),(21,3),(31,4),(53,8)],
  [(1,2),(21,3),(43,8),(63,4)],
  [(1,2),(21,3),(49,4),(59,8)],
  [(1,2),(21,4),(23,3),(43,8)],
  [(1,2),(21,4),(23,4),(43,7)],
  [(1,2),(21,4),(27,7),(47,4)]]
theorem lowBlock880OK : AllSolved lowBlock880 := by
  unfold lowBlock880
  refine addSolved (solveProfile lowW38 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW594 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW595 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW596 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW39 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW39 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW597 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW597 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW595 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW595 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW596 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW596 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW598 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW599 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW600 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW601 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW602 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW603 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW604 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW605 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock900 : List Profile := [
  [(1,2),(21,4),(27,8),(47,3)],
  [(1,2),(21,4),(31,3),(53,8)],
  [(1,2),(21,4),(31,4),(53,7)],
  [(1,2),(21,4),(43,7),(63,4)],
  [(1,2),(21,4),(43,8),(63,3)],
  [(1,2),(21,4),(49,3),(59,8)],
  [(1,2),(21,4),(49,4),(59,7)],
  [(1,2),(21,5),(43,6),(63,4)],
  [(1,2),(21,5),(43,7),(63,3)],
  [(1,2),(21,5),(43,8),(63,2)],
  [(1,2),(21,6),(43,5),(63,4)],
  [(1,2),(21,6),(43,6),(63,3)],
  [(1,2),(21,6),(43,7),(63,2)],
  [(1,2),(21,7),(41,4),(63,4)],
  [(1,2),(21,7),(43,4),(63,4)],
  [(1,2),(21,7),(43,5),(63,3)],
  [(1,2),(21,7),(45,4),(63,4)],
  [(1,2),(21,8),(41,3),(63,4)],
  [(1,2),(21,8),(41,4),(63,3)],
  [(1,2),(21,8),(43,3),(63,4)]]
theorem lowBlock900OK : AllSolved lowBlock900 := by
  unfold lowBlock900
  refine addSolved (solveProfile lowW606 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW607 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW608 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW609 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW610 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW611 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW611 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW612 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW613 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW613 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW614 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW614 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW614 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW615 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW40 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW40 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW616 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW617 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW617 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW41 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock920 : List Profile := [
  [(1,2),(21,8),(43,4),(63,3)],
  [(1,2),(21,8),(45,3),(63,4)],
  [(1,2),(21,8),(45,4),(63,3)],
  [(1,2),(23,3),(31,4),(53,8)],
  [(1,2),(23,3),(35,8),(57,4)],
  [(1,2),(23,3),(35,8),(59,4)],
  [(1,2),(23,3),(43,8),(61,4)],
  [(1,2),(23,3),(43,8),(63,4)],
  [(1,2),(23,4),(31,3),(53,8)],
  [(1,2),(23,4),(31,4),(53,7)],
  [(1,2),(23,4),(35,7),(57,4)],
  [(1,2),(23,4),(35,7),(59,4)],
  [(1,2),(23,4),(35,8),(57,3)],
  [(1,2),(23,4),(35,8),(59,3)],
  [(1,2),(23,4),(43,7),(61,4)],
  [(1,2),(23,4),(43,7),(63,4)],
  [(1,2),(23,4),(43,8),(61,3)],
  [(1,2),(23,4),(43,8),(63,3)],
  [(1,2),(23,5),(35,6),(59,4)],
  [(1,2),(23,5),(35,7),(59,3)]]
theorem lowBlock920OK : AllSolved lowBlock920 := by
  unfold lowBlock920
  refine addSolved (solveProfile lowW41 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW616 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW616 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW618 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW619 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW619 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW620 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW620 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW621 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW622 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW623 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW623 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW624 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW624 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW625 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW625 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW626 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW626 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW627 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW627 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock940 : List Profile := [
  [(1,2),(23,6),(35,5),(59,4)],
  [(1,2),(23,6),(35,6),(59,3)],
  [(1,2),(23,7),(35,4),(47,4)],
  [(1,2),(23,7),(35,4),(59,4)],
  [(1,2),(23,7),(35,5),(59,3)],
  [(1,2),(23,7),(37,4),(59,4)],
  [(1,2),(23,7),(45,4),(59,4)],
  [(1,2),(23,7),(47,4),(59,4)],
  [(1,2),(23,8),(35,3),(47,4)],
  [(1,2),(23,8),(35,3),(59,4)],
  [(1,2),(23,8),(35,4),(47,3)],
  [(1,2),(23,8),(35,4),(59,3)],
  [(1,2),(23,8),(37,3),(59,4)],
  [(1,2),(23,8),(37,4),(59,3)],
  [(1,2),(23,8),(45,3),(59,4)],
  [(1,2),(23,8),(45,4),(59,3)],
  [(1,2),(23,8),(47,3),(59,4)],
  [(1,2),(23,8),(47,4),(59,3)],
  [(1,2),(25,3),(27,4),(51,8)],
  [(1,2),(25,3),(43,8),(59,4)]]
theorem lowBlock940OK : AllSolved lowBlock940 := by
  unfold lowBlock940
  refine addSolved (solveProfile lowW628 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW628 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW629 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW630 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW631 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW42 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW629 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW629 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW632 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW632 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW633 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW633 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW634 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW635 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock960 : List Profile := [
  [(1,2),(25,3),(43,8),(61,4)],
  [(1,2),(25,3),(51,8),(53,4)],
  [(1,2),(25,4),(27,3),(51,8)],
  [(1,2),(25,4),(27,4),(51,7)],
  [(1,2),(25,4),(43,7),(59,4)],
  [(1,2),(25,4),(43,7),(61,4)],
  [(1,2),(25,4),(43,8),(59,3)],
  [(1,2),(25,4),(43,8),(61,3)],
  [(1,2),(25,4),(51,7),(53,4)],
  [(1,2),(25,4),(51,8),(53,3)],
  [(1,2),(25,5),(27,3),(51,7)],
  [(1,2),(25,5),(27,4),(51,6)],
  [(1,2),(25,5),(51,6),(53,4)],
  [(1,2),(25,5),(51,7),(53,3)],
  [(1,2),(25,5),(51,8),(53,2)],
  [(1,2),(25,6),(27,3),(51,6)],
  [(1,2),(25,6),(27,4),(51,5)],
  [(1,2),(25,6),(51,5),(53,4)],
  [(1,2),(25,6),(51,6),(53,3)],
  [(1,2),(25,6),(51,7),(53,2)]]
theorem lowBlock960OK : AllSolved lowBlock960 := by
  unfold lowBlock960
  refine addSolved (solveProfile lowW635 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW636 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW637 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW638 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW639 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW639 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW640 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW640 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW641 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW642 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW643 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW644 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW645 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW646 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW46 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW47 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW647 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW47 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW47 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW47 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock980 : List Profile := [
  [(1,2),(25,7),(27,3),(51,5)],
  [(1,2),(25,7),(27,4),(51,4)],
  [(1,2),(25,7),(27,4),(53,4)],
  [(1,2),(25,7),(29,4),(53,4)],
  [(1,2),(25,7),(49,4),(53,4)],
  [(1,2),(25,7),(51,4),(53,4)],
  [(1,2),(25,7),(51,5),(53,3)],
  [(1,2),(25,7),(51,6),(53,2)],
  [(1,2),(25,8),(27,3),(51,4)],
  [(1,2),(25,8),(27,3),(53,4)],
  [(1,2),(25,8),(27,4),(51,3)],
  [(1,2),(25,8),(27,4),(53,3)],
  [(1,2),(25,8),(29,3),(53,4)],
  [(1,2),(25,8),(29,4),(53,3)],
  [(1,2),(25,8),(49,3),(53,4)],
  [(1,2),(25,8),(49,4),(53,3)],
  [(1,2),(25,8),(51,3),(53,4)],
  [(1,2),(25,8),(51,4),(53,3)],
  [(1,2),(25,8),(51,5),(53,2)],
  [(1,2),(27,3),(43,4),(57,8)]]
theorem lowBlock980OK : AllSolved lowBlock980 := by
  unfold lowBlock980
  refine addSolved (solveProfile lowW648 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW648 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW648 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW649 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW650 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW48 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW48 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW48 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW651 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW651 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW651 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW651 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW649 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW649 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW652 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW652 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW49 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW49 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW49 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW653 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1000 : List Profile := [
  [(1,2),(27,3),(43,5),(57,7)],
  [(1,2),(27,3),(43,6),(57,6)],
  [(1,2),(27,3),(43,7),(57,5)],
  [(1,2),(27,3),(43,8),(57,4)],
  [(1,2),(27,3),(43,8),(59,4)],
  [(1,2),(27,4),(43,3),(57,8)],
  [(1,2),(27,4),(43,4),(57,7)],
  [(1,2),(27,4),(43,5),(57,6)],
  [(1,2),(27,4),(43,6),(57,5)],
  [(1,2),(27,4),(43,7),(57,4)],
  [(1,2),(27,4),(43,7),(59,4)],
  [(1,2),(27,4),(43,8),(57,3)],
  [(1,2),(27,4),(43,8),(59,3)],
  [(1,2),(27,7),(47,4),(53,4)],
  [(1,2),(27,7),(47,4),(55,4)],
  [(1,2),(27,8),(47,3),(53,4)],
  [(1,2),(27,8),(47,3),(55,4)],
  [(1,2),(27,8),(47,4),(53,3)],
  [(1,2),(27,8),(47,4),(55,3)],
  [(1,2),(29,3),(33,8),(61,4)]]
theorem lowBlock1000OK : AllSolved lowBlock1000 := by
  unfold lowBlock1000
  refine addSolved (solveProfile lowW654 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW655 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW656 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW657 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW657 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW658 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW658 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW659 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW660 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW661 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW661 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW662 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW662 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW663 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW663 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW664 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW664 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW664 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW664 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW665 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1020 : List Profile := [
  [(1,2),(29,3),(33,8),(63,4)],
  [(1,2),(29,3),(43,4),(57,8)],
  [(1,2),(29,3),(43,5),(57,7)],
  [(1,2),(29,3),(43,6),(57,6)],
  [(1,2),(29,3),(43,7),(57,5)],
  [(1,2),(29,3),(43,8),(55,4)],
  [(1,2),(29,3),(43,8),(57,4)],
  [(1,2),(29,4),(33,7),(61,4)],
  [(1,2),(29,4),(33,7),(63,4)],
  [(1,2),(29,4),(33,8),(61,3)],
  [(1,2),(29,4),(33,8),(63,3)],
  [(1,2),(29,4),(43,3),(57,8)],
  [(1,2),(29,4),(43,4),(57,7)],
  [(1,2),(29,4),(43,5),(57,6)],
  [(1,2),(29,4),(43,6),(57,5)],
  [(1,2),(29,4),(43,7),(55,4)],
  [(1,2),(29,4),(43,7),(57,4)],
  [(1,2),(29,4),(43,8),(55,3)],
  [(1,2),(29,4),(43,8),(57,3)],
  [(1,2),(29,7),(41,4),(57,4)]]
theorem lowBlock1020OK : AllSolved lowBlock1020 := by
  unfold lowBlock1020
  refine addSolved (solveProfile lowW665 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW666 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW667 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW668 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW669 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW670 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW670 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW671 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW671 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW672 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW672 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW673 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW673 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW674 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW675 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW676 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW676 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW677 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW677 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW678 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1040 : List Profile := [
  [(1,2),(29,7),(41,4),(59,4)],
  [(1,2),(29,8),(41,3),(57,4)],
  [(1,2),(29,8),(41,3),(59,4)],
  [(1,2),(29,8),(41,4),(57,3)],
  [(1,2),(29,8),(41,4),(59,3)],
  [(1,2),(31,3),(43,4),(53,8)],
  [(1,2),(31,3),(43,5),(53,7)],
  [(1,2),(31,3),(43,6),(53,6)],
  [(1,2),(31,3),(43,7),(53,5)],
  [(1,2),(31,3),(43,8),(53,4)],
  [(1,2),(31,3),(43,8),(55,4)],
  [(1,2),(31,3),(45,4),(53,8)],
  [(1,2),(31,4),(43,3),(53,8)],
  [(1,2),(31,4),(43,4),(53,7)],
  [(1,2),(31,4),(43,5),(53,6)],
  [(1,2),(31,4),(43,6),(53,5)],
  [(1,2),(31,4),(43,7),(53,4)],
  [(1,2),(31,4),(43,7),(55,4)],
  [(1,2),(31,4),(43,8),(53,3)],
  [(1,2),(31,4),(43,8),(55,3)]]
theorem lowBlock1040OK : AllSolved lowBlock1040 := by
  unfold lowBlock1040
  refine addSolved (solveProfile lowW678 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW679 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW679 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW679 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW679 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW680 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW681 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW682 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW683 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW684 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW684 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW685 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW686 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW686 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW687 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW688 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW689 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW689 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW690 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW690 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1060 : List Profile := [
  [(1,2),(31,4),(45,3),(53,8)],
  [(1,2),(31,4),(45,4),(53,7)],
  [(1,2),(31,7),(35,4),(61,4)],
  [(1,2),(31,7),(35,4),(63,4)],
  [(1,2),(31,8),(35,3),(61,4)],
  [(1,2),(31,8),(35,3),(63,4)],
  [(1,2),(31,8),(35,4),(61,3)],
  [(1,2),(31,8),(35,4),(63,3)],
  [(1,2),(33,3),(43,8),(51,4)],
  [(1,2),(33,3),(43,8),(53,4)],
  [(1,2),(33,4),(43,7),(51,4)],
  [(1,2),(33,4),(43,7),(53,4)],
  [(1,2),(33,4),(43,8),(51,3)],
  [(1,2),(33,4),(43,8),(53,3)],
  [(1,2),(35,3),(37,4),(55,8)],
  [(1,2),(35,3),(43,8),(49,4)],
  [(1,2),(35,3),(43,8),(51,4)],
  [(1,2),(35,4),(37,3),(55,8)],
  [(1,2),(35,4),(37,4),(55,7)],
  [(1,2),(35,4),(43,7),(49,4)]]
theorem lowBlock1060OK : AllSolved lowBlock1060 := by
  unfold lowBlock1060
  refine addSolved (solveProfile lowW691 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW691 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW692 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW692 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW693 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW693 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW693 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW693 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW694 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW694 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW695 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW695 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW696 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW696 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW697 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW698 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW698 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW699 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW700 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW701 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1080 : List Profile := [
  [(1,2),(35,4),(43,7),(51,4)],
  [(1,2),(35,4),(43,8),(49,3)],
  [(1,2),(35,4),(43,8),(51,3)],
  [(1,2),(37,3),(43,8),(47,4)],
  [(1,2),(37,3),(43,8),(49,4)],
  [(1,2),(37,4),(43,7),(47,4)],
  [(1,2),(37,4),(43,7),(49,4)],
  [(1,2),(37,4),(43,8),(47,3)],
  [(1,2),(37,4),(43,8),(49,3)],
  [(1,2),(39,3),(43,8),(45,4)],
  [(1,2),(39,3),(43,8),(47,4)],
  [(1,2),(39,4),(43,7),(45,4)],
  [(1,2),(39,4),(43,7),(47,4)],
  [(1,2),(39,4),(43,8),(45,3)],
  [(1,2),(39,4),(43,8),(47,3)],
  [(1,2),(41,3),(43,8),(45,4)],
  [(1,2),(41,4),(43,7),(45,4)],
  [(1,2),(41,4),(43,8),(45,3)],
  [(1,3),(3,3),(29,3),(33,8)],
  [(1,3),(3,3),(29,4),(33,7)]]
theorem lowBlock1080OK : AllSolved lowBlock1080 := by
  unfold lowBlock1080
  refine addSolved (solveProfile lowW701 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW702 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW702 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW703 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW703 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW704 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW704 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW705 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW705 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW706 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW706 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW707 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW707 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW708 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW708 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW709 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW710 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW711 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW712 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW713 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1100 : List Profile := [
  [(1,3),(3,3),(31,7),(35,4)],
  [(1,3),(3,3),(31,8),(35,3)],
  [(1,3),(3,3),(39,3),(43,8)],
  [(1,3),(3,3),(39,4),(43,7)],
  [(1,3),(3,3),(41,3),(43,8)],
  [(1,3),(3,3),(41,4),(43,7)],
  [(1,3),(3,3),(43,7),(45,4)],
  [(1,3),(3,3),(43,7),(47,4)],
  [(1,3),(3,3),(43,8),(45,3)],
  [(1,3),(3,3),(43,8),(47,3)],
  [(1,3),(3,3),(61,3),(63,8)],
  [(1,3),(3,3),(61,4),(63,7)],
  [(1,3),(3,4),(29,3),(33,7)],
  [(1,3),(3,4),(29,4),(33,6)],
  [(1,3),(3,4),(31,6),(35,4)],
  [(1,3),(3,4),(31,7),(35,3)],
  [(1,3),(3,4),(39,3),(43,7)],
  [(1,3),(3,4),(39,4),(43,6)],
  [(1,3),(3,4),(41,3),(43,7)],
  [(1,3),(3,4),(41,4),(43,6)]]
theorem lowBlock1100OK : AllSolved lowBlock1100 := by
  unfold lowBlock1100
  refine addSolved (solveProfile lowW714 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW715 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW716 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW717 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW718 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW719 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW720 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW720 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW721 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW721 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW722 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW723 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW724 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW725 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW726 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW727 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW728 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW729 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW730 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW731 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1120 : List Profile := [
  [(1,3),(3,4),(43,6),(45,4)],
  [(1,3),(3,4),(43,6),(47,4)],
  [(1,3),(3,4),(43,7),(45,3)],
  [(1,3),(3,4),(43,7),(47,3)],
  [(1,3),(3,4),(61,3),(63,7)],
  [(1,3),(3,4),(61,4),(63,6)],
  [(1,3),(3,6),(5,4),(7,4)],
  [(1,3),(3,6),(5,4),(9,4)],
  [(1,3),(3,6),(7,4),(9,4)],
  [(1,3),(3,6),(9,4),(11,4)],
  [(1,3),(3,6),(9,4),(13,4)],
  [(1,3),(3,7),(5,3),(7,4)],
  [(1,3),(3,7),(5,3),(9,4)],
  [(1,3),(3,7),(5,4),(7,3)],
  [(1,3),(3,7),(5,4),(9,3)],
  [(1,3),(3,7),(7,3),(9,4)],
  [(1,3),(3,7),(7,4),(9,3)],
  [(1,3),(3,7),(9,3),(11,4)],
  [(1,3),(3,7),(9,3),(13,4)],
  [(1,3),(3,7),(9,4),(11,3)]]
theorem lowBlock1120OK : AllSolved lowBlock1120 := by
  unfold lowBlock1120
  refine addSolved (solveProfile lowW732 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW732 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW733 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW733 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW734 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW735 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW736 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW737 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW737 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW737 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW737 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW738 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW739 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW738 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW739 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW739 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW739 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW739 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW739 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW739 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1140 : List Profile := [
  [(1,3),(3,7),(9,4),(13,3)],
  [(1,3),(3,8),(5,3),(7,3)],
  [(1,3),(3,8),(5,3),(9,3)],
  [(1,3),(3,8),(7,3),(9,3)],
  [(1,3),(3,8),(9,3),(11,3)],
  [(1,3),(3,8),(9,3),(13,3)],
  [(1,3),(5,3),(29,3),(33,8)],
  [(1,3),(5,3),(29,4),(33,7)],
  [(1,3),(5,3),(31,7),(35,4)],
  [(1,3),(5,3),(31,8),(35,3)],
  [(1,3),(5,3),(35,3),(41,8)],
  [(1,3),(5,3),(35,4),(41,7)],
  [(1,3),(5,3),(37,3),(41,8)],
  [(1,3),(5,3),(37,3),(43,8)],
  [(1,3),(5,3),(37,4),(41,7)],
  [(1,3),(5,3),(37,4),(43,7)],
  [(1,3),(5,3),(39,3),(43,8)],
  [(1,3),(5,3),(39,4),(43,7)],
  [(1,3),(5,3),(41,7),(45,4)],
  [(1,3),(5,3),(41,7),(47,4)]]
theorem lowBlock1140OK : AllSolved lowBlock1140 := by
  unfold lowBlock1140
  refine addSolved (solveProfile lowW739 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW740 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW741 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW740 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW741 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW741 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW742 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW743 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW744 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW745 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW746 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW747 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW748 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW749 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW750 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW751 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW752 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW753 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW754 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW754 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1160 : List Profile := [
  [(1,3),(5,3),(41,8),(45,3)],
  [(1,3),(5,3),(41,8),(47,3)],
  [(1,3),(5,3),(43,7),(47,4)],
  [(1,3),(5,3),(43,7),(49,4)],
  [(1,3),(5,3),(43,8),(47,3)],
  [(1,3),(5,3),(43,8),(49,3)],
  [(1,3),(5,3),(55,3),(61,8)],
  [(1,3),(5,3),(55,4),(61,7)],
  [(1,3),(5,3),(61,3),(63,8)],
  [(1,3),(5,3),(61,4),(63,7)],
  [(1,3),(5,4),(29,3),(33,7)],
  [(1,3),(5,4),(29,4),(33,6)],
  [(1,3),(5,4),(31,6),(35,4)],
  [(1,3),(5,4),(31,7),(35,3)],
  [(1,3),(5,4),(35,3),(41,7)],
  [(1,3),(5,4),(35,4),(41,6)],
  [(1,3),(5,4),(37,3),(41,7)],
  [(1,3),(5,4),(37,3),(43,7)],
  [(1,3),(5,4),(37,4),(41,6)],
  [(1,3),(5,4),(37,4),(43,6)]]
theorem lowBlock1160OK : AllSolved lowBlock1160 := by
  unfold lowBlock1160
  refine addSolved (solveProfile lowW755 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW755 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW756 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW756 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW757 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW757 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW758 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW759 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW760 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW761 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW762 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW763 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW764 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW744 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW765 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW766 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW767 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW768 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW769 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW770 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1180 : List Profile := [
  [(1,3),(5,4),(39,3),(43,7)],
  [(1,3),(5,4),(39,4),(43,6)],
  [(1,3),(5,4),(41,6),(45,4)],
  [(1,3),(5,4),(41,6),(47,4)],
  [(1,3),(5,4),(41,7),(45,3)],
  [(1,3),(5,4),(41,7),(47,3)],
  [(1,3),(5,4),(43,6),(47,4)],
  [(1,3),(5,4),(43,6),(49,4)],
  [(1,3),(5,4),(43,7),(47,3)],
  [(1,3),(5,4),(43,7),(49,3)],
  [(1,3),(5,4),(55,3),(61,7)],
  [(1,3),(5,4),(55,4),(61,6)],
  [(1,3),(5,4),(61,3),(63,7)],
  [(1,3),(5,4),(61,4),(63,6)],
  [(1,3),(5,6),(9,4),(15,4)],
  [(1,3),(5,6),(11,4),(15,4)],
  [(1,3),(5,6),(15,4),(19,4)],
  [(1,3),(5,6),(15,4),(21,4)],
  [(1,3),(5,7),(9,3),(15,4)],
  [(1,3),(5,7),(9,4),(15,3)]]
theorem lowBlock1180OK : AllSolved lowBlock1180 := by
  unfold lowBlock1180
  refine addSolved (solveProfile lowW771 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW772 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW773 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW773 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW754 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW754 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW774 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW774 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW756 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW756 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW775 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW776 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW777 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW778 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW779 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW779 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW779 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW779 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW780 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW780 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1200 : List Profile := [
  [(1,3),(5,7),(11,3),(15,4)],
  [(1,3),(5,7),(11,4),(15,3)],
  [(1,3),(5,7),(15,3),(19,4)],
  [(1,3),(5,7),(15,3),(21,4)],
  [(1,3),(5,7),(15,4),(19,3)],
  [(1,3),(5,7),(15,4),(21,3)],
  [(1,3),(5,8),(9,3),(15,3)],
  [(1,3),(5,8),(11,3),(15,3)],
  [(1,3),(5,8),(15,3),(19,3)],
  [(1,3),(5,8),(15,3),(21,3)],
  [(1,3),(7,3),(37,3),(43,8)],
  [(1,3),(7,3),(37,3),(45,8)],
  [(1,3),(7,3),(37,4),(43,7)],
  [(1,3),(7,3),(37,4),(45,7)],
  [(1,3),(7,3),(39,3),(45,8)],
  [(1,3),(7,3),(39,4),(45,7)],
  [(1,3),(7,3),(43,7),(49,4)],
  [(1,3),(7,3),(43,7),(51,4)],
  [(1,3),(7,3),(43,8),(49,3)],
  [(1,3),(7,3),(45,7),(51,4)]]
theorem lowBlock1200OK : AllSolved lowBlock1200 := by
  unfold lowBlock1200
  refine addSolved (solveProfile lowW781 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW781 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW782 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW782 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW782 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW782 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW783 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW784 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW785 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW785 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW786 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW787 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW788 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW789 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW790 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW791 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW792 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW792 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW793 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW794 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1220 : List Profile := [
  [(1,3),(7,3),(45,7),(53,4)],
  [(1,3),(7,3),(45,8),(53,3)],
  [(1,3),(7,3),(55,4),(61,7)],
  [(1,3),(7,4),(35,3),(43,7)],
  [(1,3),(7,4),(35,4),(43,6)],
  [(1,3),(7,4),(37,3),(43,7)],
  [(1,3),(7,4),(37,3),(45,7)],
  [(1,3),(7,4),(37,4),(43,6)],
  [(1,3),(7,4),(37,4),(45,6)],
  [(1,3),(7,4),(39,3),(45,7)],
  [(1,3),(7,4),(39,4),(45,6)],
  [(1,3),(7,4),(43,6),(49,4)],
  [(1,3),(7,4),(43,6),(51,4)],
  [(1,3),(7,4),(43,7),(49,3)],
  [(1,3),(7,4),(45,6),(51,4)],
  [(1,3),(7,4),(45,6),(53,4)],
  [(1,3),(7,4),(45,7),(53,3)],
  [(1,3),(7,4),(55,4),(61,6)],
  [(1,3),(7,6),(13,4),(21,4)],
  [(1,3),(7,6),(15,4),(21,4)]]
theorem lowBlock1220OK : AllSolved lowBlock1220 := by
  unfold lowBlock1220
  refine addSolved (solveProfile lowW794 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW795 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW796 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW797 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW798 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW799 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW800 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW801 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW802 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW803 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW804 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW805 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW805 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW792 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW806 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW806 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW794 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW807 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW808 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW808 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1240 : List Profile := [
  [(1,3),(7,6),(21,4),(27,4)],
  [(1,3),(7,6),(21,4),(29,4)],
  [(1,3),(7,7),(13,3),(21,4)],
  [(1,3),(7,7),(13,4),(21,3)],
  [(1,3),(7,7),(15,3),(21,4)],
  [(1,3),(7,7),(15,4),(21,3)],
  [(1,3),(7,7),(21,3),(27,4)],
  [(1,3),(7,7),(21,3),(29,4)],
  [(1,3),(7,7),(21,4),(29,3)],
  [(1,3),(7,8),(13,3),(21,3)],
  [(1,3),(7,8),(15,3),(21,3)],
  [(1,3),(7,8),(21,3),(29,3)],
  [(1,3),(9,3),(33,3),(43,8)],
  [(1,3),(9,3),(33,4),(43,7)],
  [(1,3),(9,3),(35,3),(43,8)],
  [(1,3),(9,3),(35,4),(43,7)],
  [(1,3),(9,3),(43,7),(51,4)],
  [(1,3),(9,3),(43,7),(53,4)],
  [(1,3),(9,3),(49,3),(59,8)],
  [(1,3),(9,3),(49,4),(59,7)]]
theorem lowBlock1240OK : AllSolved lowBlock1240 := by
  unfold lowBlock1240
  refine addSolved (solveProfile lowW808 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW808 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW809 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW809 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW810 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW810 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW811 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW811 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW811 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW812 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW813 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW814 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW815 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW816 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW817 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW818 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW819 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW819 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW820 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW821 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1260 : List Profile := [
  [(1,3),(9,4),(33,3),(43,7)],
  [(1,3),(9,4),(33,4),(43,6)],
  [(1,3),(9,4),(35,3),(43,7)],
  [(1,3),(9,4),(35,4),(43,6)],
  [(1,3),(9,4),(43,6),(51,4)],
  [(1,3),(9,4),(43,6),(53,4)],
  [(1,3),(9,4),(49,3),(59,7)],
  [(1,3),(9,4),(49,4),(59,6)],
  [(1,3),(9,6),(17,4),(27,4)],
  [(1,3),(9,6),(19,4),(27,4)],
  [(1,3),(9,6),(27,4),(35,4)],
  [(1,3),(9,6),(27,4),(37,4)],
  [(1,3),(9,7),(17,4),(27,3)],
  [(1,3),(9,7),(19,3),(27,4)],
  [(1,3),(9,7),(19,4),(27,3)],
  [(1,3),(9,7),(27,3),(35,4)],
  [(1,3),(9,7),(27,3),(37,4)],
  [(1,3),(9,7),(27,4),(35,3)],
  [(1,3),(9,7),(27,4),(37,3)],
  [(1,3),(9,8),(19,3),(27,3)]]
theorem lowBlock1260OK : AllSolved lowBlock1260 := by
  unfold lowBlock1260
  refine addSolved (solveProfile lowW822 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW823 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW824 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW825 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW826 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW826 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW827 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW828 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW829 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW829 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW829 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW829 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW830 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW831 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW831 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW832 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW832 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW832 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW832 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW833 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1280 : List Profile := [
  [(1,3),(9,8),(27,3),(35,3)],
  [(1,3),(9,8),(27,3),(37,3)],
  [(1,3),(11,3),(23,3),(35,8)],
  [(1,3),(11,3),(23,4),(35,7)],
  [(1,3),(11,3),(27,3),(39,8)],
  [(1,3),(11,3),(27,4),(39,7)],
  [(1,3),(11,3),(31,3),(43,8)],
  [(1,3),(11,3),(31,4),(43,7)],
  [(1,3),(11,3),(39,7),(49,4)],
  [(1,3),(11,3),(43,7),(53,4)],
  [(1,3),(11,3),(43,8),(53,3)],
  [(1,3),(11,3),(49,4),(59,7)],
  [(1,3),(11,4),(23,3),(35,7)],
  [(1,3),(11,4),(23,4),(35,6)],
  [(1,3),(11,4),(27,3),(39,7)],
  [(1,3),(11,4),(27,4),(39,6)],
  [(1,3),(11,4),(29,3),(39,7)],
  [(1,3),(11,4),(29,4),(39,6)],
  [(1,3),(11,4),(29,6),(41,4)],
  [(1,3),(11,4),(29,7),(41,3)]]
theorem lowBlock1280OK : AllSolved lowBlock1280 := by
  unfold lowBlock1280
  refine addSolved (solveProfile lowW834 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW834 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW835 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW836 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW837 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW838 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW839 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW840 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW841 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW842 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW843 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW844 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW845 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW846 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW847 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW848 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW849 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW850 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW851 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW852 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1300 : List Profile := [
  [(1,3),(11,4),(31,3),(43,7)],
  [(1,3),(11,4),(31,4),(43,6)],
  [(1,3),(11,4),(33,3),(43,7)],
  [(1,3),(11,4),(33,4),(43,6)],
  [(1,3),(11,4),(39,6),(49,4)],
  [(1,3),(11,4),(39,6),(51,4)],
  [(1,3),(11,4),(43,6),(53,4)],
  [(1,3),(11,4),(43,6),(55,4)],
  [(1,3),(11,4),(43,7),(53,3)],
  [(1,3),(11,4),(49,4),(59,6)],
  [(1,3),(11,4),(55,4),(61,6)],
  [(1,3),(11,5),(33,3),(43,6)],
  [(1,3),(11,5),(33,4),(43,5)],
  [(1,3),(11,6),(21,4),(33,4)],
  [(1,3),(11,6),(23,4),(33,4)],
  [(1,3),(11,6),(33,3),(43,5)],
  [(1,3),(11,6),(33,4),(43,4)],
  [(1,3),(11,6),(33,4),(45,4)],
  [(1,3),(11,7),(21,3),(33,4)],
  [(1,3),(11,7),(23,4),(33,3)]]
theorem lowBlock1300OK : AllSolved lowBlock1300 := by
  unfold lowBlock1300
  refine addSolved (solveProfile lowW853 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW854 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW855 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW856 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW857 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW857 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW858 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW858 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW842 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW859 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW860 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW861 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW861 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW862 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW862 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW862 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW862 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW862 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW863 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW864 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1320 : List Profile := [
  [(1,3),(11,7),(33,3),(43,4)],
  [(1,3),(11,7),(33,3),(45,4)],
  [(1,3),(11,7),(33,4),(45,3)],
  [(1,3),(11,8),(33,3),(45,3)],
  [(1,3),(13,3),(23,4),(35,7)],
  [(1,3),(13,3),(29,3),(43,8)],
  [(1,3),(13,3),(29,4),(43,7)],
  [(1,3),(13,3),(29,7),(41,4)],
  [(1,3),(13,3),(29,8),(41,3)],
  [(1,3),(13,3),(31,4),(43,7)],
  [(1,3),(13,3),(33,3),(47,8)],
  [(1,3),(13,3),(33,4),(47,7)],
  [(1,3),(13,3),(35,4),(47,7)],
  [(1,3),(13,3),(43,4),(57,7)],
  [(1,3),(13,3),(43,5),(57,6)],
  [(1,3),(13,3),(43,6),(57,5)],
  [(1,3),(13,3),(43,7),(55,4)],
  [(1,3),(13,3),(43,7),(57,4)],
  [(1,3),(13,3),(47,7),(59,4)],
  [(1,3),(13,3),(47,7),(61,4)]]
theorem lowBlock1320OK : AllSolved lowBlock1320 := by
  unfold lowBlock1320
  refine addSolved (solveProfile lowW865 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW865 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW865 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW866 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW867 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW868 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW869 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW870 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW871 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW872 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW873 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW874 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW875 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW876 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW877 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW878 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW879 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW879 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW880 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW880 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1340 : List Profile := [
  [(1,3),(13,3),(47,8),(61,3)],
  [(1,3),(13,3),(55,4),(61,7)],
  [(1,3),(13,4),(23,4),(35,6)],
  [(1,3),(13,4),(29,3),(43,7)],
  [(1,3),(13,4),(29,4),(43,6)],
  [(1,3),(13,4),(29,6),(41,4)],
  [(1,3),(13,4),(29,7),(41,3)],
  [(1,3),(13,4),(31,4),(43,6)],
  [(1,3),(13,4),(33,3),(47,7)],
  [(1,3),(13,4),(33,4),(47,6)],
  [(1,3),(13,4),(35,4),(47,6)],
  [(1,3),(13,4),(43,4),(57,6)],
  [(1,3),(13,4),(43,5),(57,5)],
  [(1,3),(13,4),(43,6),(55,4)],
  [(1,3),(13,4),(43,6),(57,4)],
  [(1,3),(13,4),(47,6),(59,4)],
  [(1,3),(13,4),(47,6),(61,4)],
  [(1,3),(13,4),(47,7),(61,3)],
  [(1,3),(13,4),(55,4),(61,6)],
  [(1,3),(13,6),(25,4),(39,4)]]
theorem lowBlock1340OK : AllSolved lowBlock1340 := by
  unfold lowBlock1340
  refine addSolved (solveProfile lowW881 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW882 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW883 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW884 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW885 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW886 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW870 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW887 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW888 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW889 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW890 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW891 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW877 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW878 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW878 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW892 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW892 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW880 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW893 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW894 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1360 : List Profile := [
  [(1,3),(13,6),(27,4),(39,4)],
  [(1,3),(13,6),(39,4),(51,4)],
  [(1,3),(13,6),(39,4),(53,4)],
  [(1,3),(13,7),(25,3),(39,4)],
  [(1,3),(13,7),(25,4),(39,3)],
  [(1,3),(13,7),(27,4),(39,3)],
  [(1,3),(13,7),(39,3),(51,4)],
  [(1,3),(13,7),(39,3),(53,4)],
  [(1,3),(13,8),(25,3),(39,3)],
  [(1,3),(15,3),(27,3),(43,8)],
  [(1,3),(15,3),(27,4),(43,7)],
  [(1,3),(15,3),(29,3),(43,8)],
  [(1,3),(15,3),(29,4),(43,7)],
  [(1,3),(15,3),(43,4),(57,7)],
  [(1,3),(15,3),(43,5),(57,6)],
  [(1,3),(15,3),(43,6),(57,5)],
  [(1,3),(15,3),(43,7),(57,4)],
  [(1,3),(15,3),(43,7),(59,4)],
  [(1,3),(15,4),(27,3),(43,7)],
  [(1,3),(15,4),(27,4),(43,6)]]
theorem lowBlock1360OK : AllSolved lowBlock1360 := by
  unfold lowBlock1360
  refine addSolved (solveProfile lowW894 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW894 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW894 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW895 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW895 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW896 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW897 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW897 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW898 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW899 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW900 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW901 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW902 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW903 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW904 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW905 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW906 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW906 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW907 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW908 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1380 : List Profile := [
  [(1,3),(15,4),(29,3),(43,7)],
  [(1,3),(15,4),(29,4),(43,6)],
  [(1,3),(15,4),(43,4),(57,6)],
  [(1,3),(15,4),(43,5),(57,5)],
  [(1,3),(15,4),(43,6),(57,4)],
  [(1,3),(15,4),(43,6),(59,4)],
  [(1,3),(15,6),(29,4),(45,4)],
  [(1,3),(15,6),(31,4),(45,4)],
  [(1,3),(15,6),(45,4),(59,4)],
  [(1,3),(15,6),(45,4),(61,4)],
  [(1,3),(15,7),(29,3),(45,4)],
  [(1,3),(15,7),(29,4),(45,3)],
  [(1,3),(15,7),(31,3),(45,4)],
  [(1,3),(15,7),(45,3),(61,4)],
  [(1,3),(15,7),(45,4),(61,3)],
  [(1,3),(15,8),(29,3),(45,3)],
  [(1,3),(15,8),(45,3),(61,3)],
  [(1,3),(17,4),(19,3),(37,7)],
  [(1,3),(17,4),(19,4),(37,6)],
  [(1,3),(17,4),(21,4),(37,6)]]
theorem lowBlock1380OK : AllSolved lowBlock1380 := by
  unfold lowBlock1380
  refine addSolved (solveProfile lowW909 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW910 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW911 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW904 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW905 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW905 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW912 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW912 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW912 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW912 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW913 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW913 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW914 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW915 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW915 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW916 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW917 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW918 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW918 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW919 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1400 : List Profile := [
  [(1,3),(17,4),(25,3),(43,7)],
  [(1,3),(17,4),(25,4),(43,6)],
  [(1,3),(17,4),(27,3),(43,7)],
  [(1,3),(17,4),(27,4),(43,6)],
  [(1,3),(17,4),(37,4),(55,6)],
  [(1,3),(17,4),(37,5),(55,5)],
  [(1,3),(17,4),(37,6),(53,4)],
  [(1,3),(17,4),(37,6),(55,4)],
  [(1,3),(17,4),(37,7),(53,3)],
  [(1,3),(17,4),(43,6),(59,4)],
  [(1,3),(17,4),(43,6),(61,4)],
  [(1,3),(17,6),(33,4),(51,4)],
  [(1,3),(17,6),(35,4),(51,4)],
  [(1,3),(17,6),(51,4),(59,4)],
  [(1,3),(17,6),(51,4),(61,4)],
  [(1,3),(17,7),(51,4),(61,3)],
  [(1,3),(19,3),(31,4),(49,7)],
  [(1,3),(19,3),(37,3),(55,8)],
  [(1,3),(19,3),(37,4),(55,7)],
  [(1,3),(19,3),(37,5),(55,6)]]
theorem lowBlock1400OK : AllSolved lowBlock1400 := by
  unfold lowBlock1400
  refine addSolved (solveProfile lowW920 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW921 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW922 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW923 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW924 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW925 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW926 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW926 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW927 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW928 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW928 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW929 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW929 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW929 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW929 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW930 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW931 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW932 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW933 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW934 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1420 : List Profile := [
  [(1,3),(19,3),(37,6),(55,5)],
  [(1,3),(19,3),(37,7),(55,4)],
  [(1,3),(19,3),(49,4),(59,7)],
  [(1,3),(19,3),(49,5),(59,6)],
  [(1,3),(19,3),(49,6),(59,5)],
  [(1,3),(19,3),(49,7),(59,4)],
  [(1,3),(19,4),(23,4),(43,6)],
  [(1,3),(19,4),(25,4),(43,6)],
  [(1,3),(19,4),(27,6),(47,4)],
  [(1,3),(19,4),(27,7),(47,3)],
  [(1,3),(19,4),(29,4),(49,6)],
  [(1,3),(19,4),(31,4),(49,6)],
  [(1,3),(19,4),(37,3),(55,7)],
  [(1,3),(19,4),(37,4),(55,6)],
  [(1,3),(19,4),(37,5),(55,5)],
  [(1,3),(19,4),(37,6),(55,4)],
  [(1,3),(19,4),(43,6),(61,4)],
  [(1,3),(19,4),(43,6),(63,4)],
  [(1,3),(19,4),(43,7),(63,3)],
  [(1,3),(19,4),(49,4),(59,6)]]
theorem lowBlock1420OK : AllSolved lowBlock1420 := by
  unfold lowBlock1420
  refine addSolved (solveProfile lowW935 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW936 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW937 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW938 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW939 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW940 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW941 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW942 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW943 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW944 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW945 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW946 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW947 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW948 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW934 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW935 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW949 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW949 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW950 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW951 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1440 : List Profile := [
  [(1,3),(19,4),(49,5),(59,5)],
  [(1,3),(19,4),(49,6),(59,4)],
  [(1,3),(19,4),(49,6),(61,4)],
  [(1,3),(19,6),(37,4),(57,4)],
  [(1,3),(19,6),(39,4),(57,4)],
  [(1,3),(19,6),(51,4),(57,4)],
  [(1,3),(19,6),(53,4),(57,4)],
  [(1,3),(19,7),(39,3),(57,4)],
  [(1,3),(21,3),(31,3),(53,8)],
  [(1,3),(21,3),(31,4),(53,7)],
  [(1,3),(21,4),(23,4),(43,6)],
  [(1,3),(21,4),(27,6),(47,4)],
  [(1,3),(21,4),(31,3),(53,7)],
  [(1,3),(21,4),(31,4),(53,6)],
  [(1,3),(21,4),(43,6),(63,4)],
  [(1,3),(21,4),(43,7),(63,3)],
  [(1,3),(21,4),(49,3),(59,7)],
  [(1,3),(21,4),(49,4),(59,6)],
  [(1,3),(21,5),(43,5),(63,4)],
  [(1,3),(21,5),(43,6),(63,3)]]
theorem lowBlock1440OK : AllSolved lowBlock1440 := by
  unfold lowBlock1440
  refine addSolved (solveProfile lowW938 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW939 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW939 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW952 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW952 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW953 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW954 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW955 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW956 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW957 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW958 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW959 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW960 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW961 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW962 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW963 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW964 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW965 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW966 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW966 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1460 : List Profile := [
  [(1,3),(21,6),(41,4),(63,4)],
  [(1,3),(21,6),(43,4),(63,4)],
  [(1,3),(21,6),(45,4),(63,4)],
  [(1,3),(21,7),(41,4),(63,3)],
  [(1,3),(23,3),(35,7),(57,4)],
  [(1,3),(23,4),(31,4),(53,6)],
  [(1,3),(23,4),(35,6),(57,4)],
  [(1,3),(23,4),(35,6),(59,4)],
  [(1,3),(23,4),(43,6),(61,4)],
  [(1,3),(23,4),(43,6),(63,4)],
  [(1,3),(23,5),(35,5),(59,4)],
  [(1,3),(23,6),(35,4),(59,4)],
  [(1,3),(23,6),(37,4),(59,4)],
  [(1,3),(23,6),(45,4),(59,4)],
  [(1,3),(23,6),(47,4),(59,4)],
  [(1,3),(23,7),(47,3),(59,4)],
  [(1,3),(25,3),(27,4),(51,7)],
  [(1,3),(25,3),(43,7),(61,4)],
  [(1,3),(25,4),(27,4),(51,6)],
  [(1,3),(25,4),(43,6),(59,4)]]
theorem lowBlock1460OK : AllSolved lowBlock1460 := by
  unfold lowBlock1460
  refine addSolved (solveProfile lowW967 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW967 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW968 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW969 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW970 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW971 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW972 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW972 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW973 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW973 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW974 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW71 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW975 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW976 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW976 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW977 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW978 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW979 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW980 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW981 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1480 : List Profile := [
  [(1,3),(25,4),(43,6),(61,4)],
  [(1,3),(25,4),(51,6),(53,4)],
  [(1,3),(25,4),(51,7),(53,3)],
  [(1,3),(25,5),(27,4),(51,5)],
  [(1,3),(25,5),(51,5),(53,4)],
  [(1,3),(25,5),(51,6),(53,3)],
  [(1,3),(25,6),(27,4),(51,4)],
  [(1,3),(25,6),(27,4),(53,4)],
  [(1,3),(25,6),(29,4),(53,4)],
  [(1,3),(25,6),(49,4),(53,4)],
  [(1,3),(25,6),(51,4),(53,4)],
  [(1,3),(25,6),(51,5),(53,3)],
  [(1,3),(25,7),(29,4),(53,3)],
  [(1,3),(25,7),(51,4),(53,3)],
  [(1,3),(27,4),(43,4),(57,6)],
  [(1,3),(27,4),(43,5),(57,5)],
  [(1,3),(27,4),(43,6),(57,4)],
  [(1,3),(27,4),(43,6),(59,4)],
  [(1,3),(27,6),(47,4),(53,4)],
  [(1,3),(27,6),(47,4),(55,4)]]
theorem lowBlock1480OK : AllSolved lowBlock1480 := by
  unfold lowBlock1480
  refine addSolved (solveProfile lowW981 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW982 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW983 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW984 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW985 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW985 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW986 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW987 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW988 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW987 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW987 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW77 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW989 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW78 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW990 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW991 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW992 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW992 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW993 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW993 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1500 : List Profile := [
  [(1,3),(27,7),(47,3),(53,4)],
  [(1,3),(29,3),(33,7),(61,4)],
  [(1,3),(29,4),(33,6),(61,4)],
  [(1,3),(29,4),(33,6),(63,4)],
  [(1,3),(29,4),(33,7),(63,3)],
  [(1,3),(29,4),(43,4),(57,6)],
  [(1,3),(29,4),(43,5),(57,5)],
  [(1,3),(29,4),(43,6),(55,4)],
  [(1,3),(29,4),(43,6),(57,4)],
  [(1,3),(29,6),(41,4),(57,4)],
  [(1,3),(29,6),(41,4),(59,4)],
  [(1,3),(31,3),(45,4),(53,7)],
  [(1,3),(31,4),(43,4),(53,6)],
  [(1,3),(31,4),(43,5),(53,5)],
  [(1,3),(31,4),(43,6),(53,4)],
  [(1,3),(31,4),(43,6),(55,4)],
  [(1,3),(31,4),(45,4),(53,6)],
  [(1,3),(31,6),(35,4),(61,4)],
  [(1,3),(31,6),(35,4),(63,4)],
  [(1,3),(33,4),(43,6),(51,4)]]
theorem lowBlock1500OK : AllSolved lowBlock1500 := by
  unfold lowBlock1500
  refine addSolved (solveProfile lowW994 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW995 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW996 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW996 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW995 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW997 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW998 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW999 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW999 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1000 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1000 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1001 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1002 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1003 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1004 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1004 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1005 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1006 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1006 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1007 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1520 : List Profile := [
  [(1,3),(33,4),(43,6),(53,4)],
  [(1,3),(35,4),(37,3),(55,7)],
  [(1,3),(35,4),(37,4),(55,6)],
  [(1,3),(35,4),(43,6),(49,4)],
  [(1,3),(35,4),(43,6),(51,4)],
  [(1,3),(37,4),(43,6),(47,4)],
  [(1,3),(37,4),(43,6),(49,4)],
  [(1,3),(39,4),(43,6),(45,4)],
  [(1,3),(39,4),(43,6),(47,4)],
  [(1,3),(41,4),(43,6),(45,4)],
  [(1,4),(3,4),(29,4),(33,5)],
  [(1,4),(3,4),(31,5),(35,4)],
  [(1,4),(3,4),(39,4),(43,5)],
  [(1,4),(3,4),(41,4),(43,5)],
  [(1,4),(3,4),(43,5),(45,4)],
  [(1,4),(3,4),(43,5),(47,4)],
  [(1,4),(3,4),(61,4),(63,5)],
  [(1,4),(3,5),(5,4),(7,4)],
  [(1,4),(3,5),(5,4),(9,4)],
  [(1,4),(3,5),(7,4),(9,4)]]
theorem lowBlock1520OK : AllSolved lowBlock1520 := by
  unfold lowBlock1520
  refine addSolved (solveProfile lowW1007 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1008 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1008 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1009 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1009 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1010 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1010 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1011 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1011 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1012 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1013 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1014 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1015 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1016 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1017 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1017 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1018 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1019 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1020 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1020 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1540 : List Profile := [
  [(1,4),(3,5),(9,4),(11,4)],
  [(1,4),(3,5),(9,4),(13,4)],
  [(1,4),(5,4),(29,4),(33,5)],
  [(1,4),(5,4),(31,5),(35,4)],
  [(1,4),(5,4),(35,4),(41,5)],
  [(1,4),(5,4),(37,4),(41,5)],
  [(1,4),(5,4),(37,4),(43,5)],
  [(1,4),(5,4),(39,4),(43,5)],
  [(1,4),(5,4),(41,5),(45,4)],
  [(1,4),(5,4),(41,5),(47,4)],
  [(1,4),(5,4),(43,5),(47,4)],
  [(1,4),(5,4),(43,5),(49,4)],
  [(1,4),(5,4),(55,4),(61,5)],
  [(1,4),(5,4),(61,4),(63,5)],
  [(1,4),(5,5),(9,4),(15,4)],
  [(1,4),(5,5),(11,4),(15,4)],
  [(1,4),(5,5),(15,4),(19,4)],
  [(1,4),(5,5),(15,4),(21,4)],
  [(1,4),(7,4),(37,4),(43,5)],
  [(1,4),(7,4),(37,4),(45,5)]]
theorem lowBlock1540OK : AllSolved lowBlock1540 := by
  unfold lowBlock1540
  refine addSolved (solveProfile lowW1020 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1020 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1021 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1022 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1023 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1024 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1024 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1025 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1026 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1026 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1027 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1027 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1028 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1029 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1030 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1031 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1032 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1032 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1033 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1033 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1560 : List Profile := [
  [(1,4),(7,4),(39,4),(45,5)],
  [(1,4),(7,4),(43,5),(49,4)],
  [(1,4),(7,4),(45,5),(53,4)],
  [(1,4),(7,5),(13,4),(21,4)],
  [(1,4),(7,5),(15,4),(21,4)],
  [(1,4),(7,5),(21,4),(29,4)],
  [(1,4),(9,4),(33,4),(43,5)],
  [(1,4),(9,4),(35,4),(43,5)],
  [(1,4),(9,4),(49,4),(59,5)],
  [(1,4),(9,5),(19,4),(27,4)],
  [(1,4),(9,5),(27,4),(35,4)],
  [(1,4),(9,5),(27,4),(37,4)],
  [(1,4),(11,4),(23,4),(35,5)],
  [(1,4),(11,4),(27,4),(39,5)],
  [(1,4),(11,4),(31,4),(43,5)],
  [(1,4),(11,4),(43,5),(53,4)],
  [(1,4),(11,5),(33,4),(45,4)],
  [(1,4),(13,4),(29,4),(43,5)],
  [(1,4),(13,4),(29,5),(41,4)],
  [(1,4),(13,4),(33,4),(47,5)]]
theorem lowBlock1560OK : AllSolved lowBlock1560 := by
  unfold lowBlock1560
  refine addSolved (solveProfile lowW1034 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1035 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1036 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1037 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1038 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1039 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1040 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1041 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1042 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1043 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1044 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1044 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1045 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1046 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1047 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1048 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1049 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1050 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1050 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1051 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1580 : List Profile := [
  [(1,4),(13,4),(47,5),(61,4)],
  [(1,4),(13,5),(25,4),(39,4)],
  [(1,4),(15,4),(27,4),(43,5)],
  [(1,4),(15,4),(29,4),(43,5)],
  [(1,4),(15,5),(29,4),(45,4)],
  [(1,4),(15,5),(45,4),(61,4)],
  [(1,4),(19,4),(37,4),(55,5)],
  [(1,4),(21,4),(31,4),(53,5)],
  [(1,1),(3,1),(41,3),(43,8),(45,4)],
  [(1,1),(3,1),(41,4),(43,7),(45,4)],
  [(1,1),(3,1),(41,4),(43,8),(45,3)],
  [(1,1),(3,2),(5,2),(61,4),(63,8)],
  [(1,1),(3,2),(29,2),(33,8),(63,4)],
  [(1,1),(3,2),(31,8),(35,2),(63,4)],
  [(1,1),(3,2),(39,2),(43,8),(45,4)],
  [(1,1),(3,2),(39,4),(43,8),(47,2)],
  [(1,1),(3,2),(41,2),(43,8),(45,4)],
  [(1,1),(3,2),(41,3),(43,7),(45,4)],
  [(1,1),(3,2),(41,3),(43,8),(45,3)],
  [(1,1),(3,2),(41,4),(43,6),(45,4)]]
theorem lowBlock1580OK : AllSolved lowBlock1580 := by
  unfold lowBlock1580
  refine addSolved (solveProfile lowW1052 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1053 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1054 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1055 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1056 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1057 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1058 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1059 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1060 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1061 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1061 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1062 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1063 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1064 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1065 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1066 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1067 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1068 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1068 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1069 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1600 : List Profile := [
  [(1,1),(3,2),(41,4),(43,7),(45,3)],
  [(1,1),(3,2),(41,4),(43,8),(45,2)],
  [(1,1),(3,3),(5,1),(61,4),(63,8)],
  [(1,1),(3,3),(5,2),(61,3),(63,8)],
  [(1,1),(3,3),(5,2),(61,4),(63,7)],
  [(1,1),(3,3),(39,1),(43,8),(45,4)],
  [(1,1),(3,3),(39,2),(43,7),(45,4)],
  [(1,1),(3,3),(39,2),(43,8),(45,3)],
  [(1,1),(3,4),(5,1),(61,3),(63,8)],
  [(1,1),(3,4),(5,1),(61,4),(63,7)],
  [(1,1),(3,4),(5,2),(61,2),(63,8)],
  [(1,1),(3,4),(5,2),(61,3),(63,7)],
  [(1,1),(3,4),(5,2),(61,4),(63,6)],
  [(1,1),(3,4),(39,1),(43,7),(45,4)],
  [(1,1),(3,4),(39,1),(43,8),(45,3)],
  [(1,1),(3,4),(39,2),(43,6),(45,4)],
  [(1,1),(3,4),(39,2),(43,7),(45,3)],
  [(1,1),(3,4),(39,2),(43,8),(45,2)],
  [(1,1),(3,6),(5,4),(7,4),(9,2)],
  [(1,1),(3,7),(5,3),(7,4),(9,2)]]
theorem lowBlock1600OK : AllSolved lowBlock1600 := by
  unfold lowBlock1600
  refine addSolved (solveProfile lowW1069 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1069 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1070 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1070 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1071 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1072 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1073 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1073 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1074 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1075 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1075 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1075 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1076 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1076 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1077 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1077 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1077 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1078 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1079 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1620 : List Profile := [
  [(1,1),(3,7),(5,4),(7,3),(9,2)],
  [(1,1),(3,7),(5,4),(7,4),(9,1)],
  [(1,1),(3,8),(5,2),(7,4),(9,2)],
  [(1,1),(3,8),(5,3),(7,3),(9,2)],
  [(1,1),(3,8),(5,3),(7,4),(9,1)],
  [(1,1),(3,8),(5,4),(7,2),(9,2)],
  [(1,1),(3,8),(5,4),(7,3),(9,1)],
  [(1,1),(3,8),(5,4),(9,2),(11,2)],
  [(1,1),(3,8),(7,4),(9,2),(13,2)],
  [(1,1),(5,2),(29,2),(33,8),(61,4)],
  [(1,1),(5,2),(31,8),(35,2),(61,4)],
  [(1,1),(5,2),(35,2),(41,8),(47,4)],
  [(1,1),(5,2),(37,2),(41,8),(45,4)],
  [(1,1),(5,2),(37,4),(43,8),(49,2)],
  [(1,1),(5,2),(39,2),(43,8),(47,4)],
  [(1,1),(5,4),(11,2),(55,2),(61,8)],
  [(1,1),(5,4),(37,2),(43,8),(47,2)],
  [(1,1),(5,8),(9,4),(15,2),(19,2)],
  [(1,1),(5,8),(11,4),(15,2),(21,2)],
  [(1,1),(7,2),(35,4),(43,8),(51,2)]]
theorem lowBlock1620OK : AllSolved lowBlock1620 := by
  unfold lowBlock1620
  refine addSolved (solveProfile lowW1079 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1079 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1080 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1081 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1082 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1083 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1084 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1085 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1086 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1087 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1088 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1640 : List Profile := [
  [(1,1),(7,2),(37,2),(43,8),(49,4)],
  [(1,1),(7,2),(37,4),(45,8),(53,2)],
  [(1,1),(7,2),(39,4),(45,8),(51,2)],
  [(1,1),(7,4),(13,2),(55,2),(61,8)],
  [(1,1),(7,4),(15,4),(23,4),(45,4)],
  [(1,1),(7,4),(15,4),(45,4),(53,4)],
  [(1,1),(7,4),(35,2),(43,8),(49,2)],
  [(1,1),(7,8),(13,4),(21,2),(27,2)],
  [(1,1),(7,8),(15,4),(21,2),(29,2)],
  [(1,1),(9,2),(11,2),(49,4),(59,8)],
  [(1,1),(9,2),(19,2),(49,4),(59,8)],
  [(1,1),(9,2),(33,4),(43,8),(53,2)],
  [(1,1),(9,2),(35,2),(43,8),(51,4)],
  [(1,1),(9,3),(19,1),(49,4),(59,8)],
  [(1,1),(9,3),(19,2),(49,3),(59,8)],
  [(1,1),(9,3),(19,2),(49,4),(59,7)],
  [(1,1),(9,4),(17,4),(25,4),(51,4)],
  [(1,1),(9,4),(17,4),(43,4),(51,4)],
  [(1,1),(9,4),(17,4),(43,4),(59,4)],
  [(1,1),(9,4),(17,4),(51,4),(59,4)]]
theorem lowBlock1640OK : AllSolved lowBlock1640 := by
  unfold lowBlock1640
  refine addSolved (solveProfile lowW1089 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1090 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1091 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1092 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1093 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1093 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1094 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1095 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1096 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1097 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1098 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1099 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1100 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1099 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1101 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1101 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1660 : List Profile := [
  [(1,1),(9,4),(19,1),(49,3),(59,8)],
  [(1,1),(9,4),(19,1),(49,4),(59,7)],
  [(1,1),(9,4),(19,2),(49,2),(59,8)],
  [(1,1),(9,4),(19,2),(49,3),(59,7)],
  [(1,1),(9,4),(19,2),(49,4),(59,6)],
  [(1,1),(9,4),(19,4),(29,4),(39,4)],
  [(1,1),(9,4),(19,4),(39,4),(49,4)],
  [(1,1),(9,4),(25,4),(43,4),(51,4)],
  [(1,1),(9,4),(27,4),(37,4),(55,4)],
  [(1,1),(9,4),(33,2),(43,8),(51,2)],
  [(1,1),(9,4),(37,4),(45,4),(55,4)],
  [(1,1),(9,8),(17,4),(27,2),(35,2)],
  [(1,1),(9,8),(19,4),(27,2),(37,2)],
  [(1,1),(11,1),(23,3),(35,8),(59,4)],
  [(1,1),(11,1),(23,4),(35,7),(59,4)],
  [(1,1),(11,1),(23,4),(35,8),(59,3)],
  [(1,1),(11,2),(23,2),(35,8),(59,4)],
  [(1,1),(11,2),(23,3),(35,7),(59,4)],
  [(1,1),(11,2),(23,3),(35,8),(59,3)],
  [(1,1),(11,2),(23,4),(35,6),(59,4)]]
theorem lowBlock1660OK : AllSolved lowBlock1660 := by
  unfold lowBlock1660
  refine addSolved (solveProfile lowW1103 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1104 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1104 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1104 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1105 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1106 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1107 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1108 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1109 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1110 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1111 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1111 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1112 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1113 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1114 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1115 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1680 : List Profile := [
  [(1,1),(11,2),(23,4),(35,7),(59,3)],
  [(1,1),(11,2),(23,4),(35,8),(59,2)],
  [(1,1),(11,2),(27,2),(39,8),(51,4)],
  [(1,1),(11,2),(29,2),(39,8),(49,4)],
  [(1,1),(11,2),(29,8),(41,2),(59,4)],
  [(1,1),(11,2),(31,4),(43,8),(55,2)],
  [(1,1),(11,2),(33,2),(43,8),(53,4)],
  [(1,1),(11,3),(23,2),(35,7),(59,4)],
  [(1,1),(11,3),(23,2),(35,8),(59,3)],
  [(1,1),(11,3),(23,3),(35,6),(59,4)],
  [(1,1),(11,3),(23,3),(35,7),(59,3)],
  [(1,1),(11,3),(23,3),(35,8),(59,2)],
  [(1,1),(11,3),(23,4),(35,5),(59,4)],
  [(1,1),(11,3),(23,4),(35,6),(59,3)],
  [(1,1),(11,3),(23,4),(35,7),(59,2)],
  [(1,1),(11,3),(23,4),(35,8),(59,1)],
  [(1,1),(11,3),(31,1),(43,8),(53,4)],
  [(1,1),(11,3),(33,1),(43,8),(53,4)],
  [(1,1),(11,4),(21,2),(49,2),(59,8)],
  [(1,1),(11,4),(21,4),(43,4),(53,4)]]
theorem lowBlock1680OK : AllSolved lowBlock1680 := by
  unfold lowBlock1680
  refine addSolved (solveProfile lowW1116 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1116 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1117 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1118 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1119 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1120 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1121 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1122 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1124 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1122 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1123 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1125 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1125 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1126 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1126 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1127 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1128 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1129 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1130 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1700 : List Profile := [
  [(1,1),(11,4),(23,2),(35,6),(59,4)],
  [(1,1),(11,4),(23,2),(35,7),(59,3)],
  [(1,1),(11,4),(23,2),(35,8),(59,2)],
  [(1,1),(11,4),(23,3),(35,5),(59,4)],
  [(1,1),(11,4),(23,3),(35,6),(59,3)],
  [(1,1),(11,4),(23,3),(35,7),(59,2)],
  [(1,1),(11,4),(23,3),(35,8),(59,1)],
  [(1,1),(11,4),(23,4),(35,4),(47,4)],
  [(1,1),(11,4),(23,4),(35,4),(59,4)],
  [(1,1),(11,4),(23,4),(35,5),(59,3)],
  [(1,1),(11,4),(23,4),(35,6),(59,2)],
  [(1,1),(11,4),(23,4),(35,7),(59,1)],
  [(1,1),(11,4),(23,4),(47,4),(59,4)],
  [(1,1),(11,4),(31,1),(43,7),(53,4)],
  [(1,1),(11,4),(31,1),(43,8),(53,3)],
  [(1,1),(11,4),(31,2),(43,8),(53,2)],
  [(1,1),(11,4),(33,1),(43,7),(53,4)],
  [(1,1),(11,4),(33,1),(43,8),(53,3)],
  [(1,1),(11,6),(21,4),(33,2),(43,4)],
  [(1,1),(11,7),(21,3),(33,2),(43,4)]]
theorem lowBlock1700OK : AllSolved lowBlock1700 := by
  unfold lowBlock1700
  refine addSolved (solveProfile lowW1131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1131 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1132 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1134 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW161 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW161 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW161 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1135 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1136 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1137 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW174 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1138 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1720 : List Profile := [
  [(1,1),(11,7),(21,4),(33,2),(43,3)],
  [(1,1),(11,8),(21,2),(33,2),(43,4)],
  [(1,1),(11,8),(21,3),(33,2),(43,3)],
  [(1,1),(11,8),(21,4),(33,2),(43,2)],
  [(1,1),(11,8),(23,4),(33,2),(45,2)],
  [(1,1),(13,1),(23,3),(35,8),(57,4)],
  [(1,1),(13,1),(23,4),(35,7),(57,4)],
  [(1,1),(13,1),(23,4),(35,8),(57,3)],
  [(1,1),(13,1),(29,3),(43,8),(57,4)],
  [(1,1),(13,1),(29,4),(43,7),(57,4)],
  [(1,1),(13,1),(29,4),(43,8),(57,3)],
  [(1,1),(13,2),(15,2),(43,4),(57,8)],
  [(1,1),(13,2),(15,3),(43,3),(57,8)],
  [(1,1),(13,2),(15,3),(43,4),(57,7)],
  [(1,1),(13,2),(15,4),(43,2),(57,8)],
  [(1,1),(13,2),(15,4),(43,3),(57,7)],
  [(1,1),(13,2),(15,4),(43,4),(57,6)],
  [(1,1),(13,2),(23,2),(35,8),(57,4)],
  [(1,1),(13,2),(23,3),(35,7),(57,4)],
  [(1,1),(13,2),(23,3),(35,8),(57,3)]]
theorem lowBlock1720OK : AllSolved lowBlock1720 := by
  unfold lowBlock1720
  refine addSolved (solveProfile lowW1138 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW16 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1139 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1140 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1140 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1141 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1142 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1142 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1143 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1146 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1147 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1147 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1740 : List Profile := [
  [(1,1),(13,2),(23,4),(35,6),(57,4)],
  [(1,1),(13,2),(23,4),(35,7),(57,3)],
  [(1,1),(13,2),(23,4),(35,8),(57,2)],
  [(1,1),(13,2),(27,2),(43,4),(57,8)],
  [(1,1),(13,2),(29,2),(43,8),(57,4)],
  [(1,1),(13,2),(29,3),(43,7),(57,4)],
  [(1,1),(13,2),(29,3),(43,8),(57,3)],
  [(1,1),(13,2),(29,4),(43,6),(57,4)],
  [(1,1),(13,2),(29,4),(43,7),(57,3)],
  [(1,1),(13,2),(29,4),(43,8),(57,2)],
  [(1,1),(13,2),(29,8),(41,2),(57,4)],
  [(1,1),(13,2),(31,2),(43,8),(55,4)],
  [(1,1),(13,2),(33,4),(47,8),(61,2)],
  [(1,1),(13,2),(35,4),(47,8),(59,2)],
  [(1,1),(13,3),(27,2),(43,3),(57,8)],
  [(1,1),(13,3),(27,2),(43,4),(57,7)],
  [(1,1),(13,4),(25,4),(39,4),(51,4)],
  [(1,1),(13,4),(27,2),(43,2),(57,8)],
  [(1,1),(13,4),(27,2),(43,3),(57,7)],
  [(1,1),(13,4),(27,2),(43,4),(57,6)]]
theorem lowBlock1740OK : AllSolved lowBlock1740 := by
  unfold lowBlock1740
  refine addSolved (solveProfile lowW1148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1148 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1149 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1150 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1151 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1152 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1152 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1152 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1153 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1154 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1155 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1156 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1157 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1158 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1160 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1160 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1760 : List Profile := [
  [(1,1),(13,4),(29,2),(43,8),(55,2)],
  [(1,1),(13,5),(25,3),(39,4),(51,4)],
  [(1,1),(13,5),(25,4),(39,3),(51,4)],
  [(1,1),(13,5),(25,4),(39,4),(51,3)],
  [(1,1),(13,6),(25,2),(39,4),(51,4)],
  [(1,1),(13,6),(25,3),(39,3),(51,4)],
  [(1,1),(13,6),(25,3),(39,4),(51,3)],
  [(1,1),(13,6),(25,4),(39,2),(51,4)],
  [(1,1),(13,6),(25,4),(39,3),(51,3)],
  [(1,1),(13,6),(25,4),(39,4),(51,2)],
  [(1,1),(13,7),(25,1),(39,4),(51,4)],
  [(1,1),(13,7),(25,2),(39,3),(51,4)],
  [(1,1),(13,7),(25,2),(39,4),(51,3)],
  [(1,1),(13,7),(25,3),(39,2),(51,4)],
  [(1,1),(13,7),(25,3),(39,3),(51,3)],
  [(1,1),(13,7),(25,3),(39,4),(51,2)],
  [(1,1),(13,7),(25,4),(39,1),(51,4)],
  [(1,1),(13,7),(25,4),(39,2),(51,3)],
  [(1,1),(13,7),(25,4),(39,3),(51,2)],
  [(1,1),(13,8),(25,1),(39,3),(51,4)]]
theorem lowBlock1760OK : AllSolved lowBlock1760 := by
  unfold lowBlock1760
  refine addSolved (solveProfile lowW1161 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1162 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1163 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1162 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1164 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1165 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1166 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1780 : List Profile := [
  [(1,1),(13,8),(25,1),(39,4),(51,3)],
  [(1,1),(13,8),(25,2),(39,2),(51,4)],
  [(1,1),(13,8),(25,2),(39,3),(51,3)],
  [(1,1),(13,8),(25,2),(39,4),(51,2)],
  [(1,1),(13,8),(25,3),(39,1),(51,4)],
  [(1,1),(13,8),(25,3),(39,2),(51,3)],
  [(1,1),(13,8),(25,3),(39,3),(51,2)],
  [(1,1),(13,8),(25,4),(39,1),(51,3)],
  [(1,1),(13,8),(25,4),(39,2),(51,2)],
  [(1,1),(13,8),(27,4),(39,2),(53,2)],
  [(1,1),(15,1),(29,1),(43,6),(57,8)],
  [(1,1),(15,1),(29,1),(43,7),(57,7)],
  [(1,1),(15,1),(29,1),(43,8),(57,6)],
  [(1,1),(15,1),(29,2),(43,5),(57,8)],
  [(1,1),(15,1),(29,2),(43,6),(57,7)],
  [(1,1),(15,1),(29,2),(43,7),(57,6)],
  [(1,1),(15,1),(29,2),(43,8),(57,5)],
  [(1,1),(15,1),(29,3),(43,4),(57,8)],
  [(1,1),(15,1),(29,3),(43,5),(57,7)],
  [(1,1),(15,1),(29,3),(43,6),(57,6)]]
theorem lowBlock1780OK : AllSolved lowBlock1780 := by
  unfold lowBlock1780
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1167 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1168 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1169 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1170 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1171 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1172 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1173 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1174 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1174 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1174 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1800 : List Profile := [
  [(1,1),(15,1),(29,3),(43,7),(57,5)],
  [(1,1),(15,1),(29,3),(43,8),(57,4)],
  [(1,1),(15,1),(29,4),(43,3),(57,8)],
  [(1,1),(15,1),(29,4),(43,4),(57,7)],
  [(1,1),(15,1),(29,4),(43,5),(57,6)],
  [(1,1),(15,1),(29,4),(43,6),(57,5)],
  [(1,1),(15,1),(29,4),(43,7),(57,4)],
  [(1,1),(15,1),(29,4),(43,8),(57,3)],
  [(1,1),(15,2),(27,4),(43,8),(59,2)],
  [(1,1),(15,2),(29,1),(43,5),(57,8)],
  [(1,1),(15,2),(29,1),(43,6),(57,7)],
  [(1,1),(15,2),(29,1),(43,7),(57,6)],
  [(1,1),(15,2),(29,1),(43,8),(57,5)],
  [(1,1),(15,2),(29,2),(43,4),(57,8)],
  [(1,1),(15,2),(29,2),(43,5),(57,7)],
  [(1,1),(15,2),(29,2),(43,6),(57,6)],
  [(1,1),(15,2),(29,2),(43,7),(57,5)],
  [(1,1),(15,2),(29,2),(43,8),(57,4)],
  [(1,1),(15,2),(29,3),(43,3),(57,8)],
  [(1,1),(15,2),(29,3),(43,4),(57,7)]]
theorem lowBlock1800OK : AllSolved lowBlock1800 := by
  unfold lowBlock1800
  refine addSolved (solveProfile lowW1174 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1175 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1176 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1176 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1176 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1176 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1177 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1177 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1178 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1179 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW200 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW201 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW202 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1180 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1181 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1182 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1183 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1184 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1185 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1185 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1820 : List Profile := [
  [(1,1),(15,2),(29,3),(43,5),(57,6)],
  [(1,1),(15,2),(29,3),(43,6),(57,5)],
  [(1,1),(15,2),(29,3),(43,7),(57,4)],
  [(1,1),(15,2),(29,3),(43,8),(57,3)],
  [(1,1),(15,2),(29,4),(43,2),(57,8)],
  [(1,1),(15,2),(29,4),(43,3),(57,7)],
  [(1,1),(15,2),(29,4),(43,4),(57,6)],
  [(1,1),(15,2),(29,4),(43,5),(57,5)],
  [(1,1),(15,2),(29,4),(43,6),(57,4)],
  [(1,1),(15,2),(29,4),(43,7),(57,3)],
  [(1,1),(15,2),(29,4),(43,8),(57,2)],
  [(1,1),(15,3),(27,1),(43,8),(57,4)],
  [(1,1),(15,3),(29,1),(43,4),(57,8)],
  [(1,1),(15,3),(29,1),(43,5),(57,7)],
  [(1,1),(15,3),(29,1),(43,6),(57,6)],
  [(1,1),(15,3),(29,1),(43,7),(57,5)],
  [(1,1),(15,3),(29,1),(43,8),(57,4)],
  [(1,1),(15,3),(29,2),(43,3),(57,8)],
  [(1,1),(15,3),(29,2),(43,4),(57,7)],
  [(1,1),(15,3),(29,2),(43,5),(57,6)]]
theorem lowBlock1820OK : AllSolved lowBlock1820 := by
  unfold lowBlock1820
  refine addSolved (solveProfile lowW1186 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1187 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1188 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1189 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1190 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1191 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1191 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1192 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1193 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW203 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW204 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW205 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW206 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1194 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1193 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW203 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1840 : List Profile := [
  [(1,1),(15,3),(29,2),(43,6),(57,5)],
  [(1,1),(15,3),(29,2),(43,7),(57,4)],
  [(1,1),(15,3),(29,2),(43,8),(57,3)],
  [(1,1),(15,3),(29,3),(43,2),(57,8)],
  [(1,1),(15,3),(29,3),(43,3),(57,7)],
  [(1,1),(15,3),(29,3),(43,4),(57,6)],
  [(1,1),(15,3),(29,3),(43,5),(57,5)],
  [(1,1),(15,3),(29,3),(43,6),(57,4)],
  [(1,1),(15,3),(29,3),(43,7),(57,3)],
  [(1,1),(15,3),(29,3),(43,8),(57,2)],
  [(1,1),(15,3),(29,4),(43,2),(57,7)],
  [(1,1),(15,3),(29,4),(43,3),(57,6)],
  [(1,1),(15,3),(29,4),(43,4),(57,5)],
  [(1,1),(15,3),(29,4),(43,5),(57,4)],
  [(1,1),(15,3),(29,4),(43,6),(57,3)],
  [(1,1),(15,3),(29,4),(43,7),(57,2)],
  [(1,1),(15,4),(27,1),(43,7),(57,4)],
  [(1,1),(15,4),(27,1),(43,8),(57,3)],
  [(1,1),(15,4),(27,2),(43,8),(57,2)],
  [(1,1),(15,4),(29,1),(43,3),(57,8)]]
theorem lowBlock1840OK : AllSolved lowBlock1840 := by
  unfold lowBlock1840
  refine addSolved (solveProfile lowW204 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW205 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW206 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1195 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1194 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1193 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW203 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW204 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW205 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW206 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1196 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1196 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1196 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1196 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1196 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1197 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1198 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1198 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1199 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1200 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1860 : List Profile := [
  [(1,1),(15,4),(29,1),(43,4),(57,7)],
  [(1,1),(15,4),(29,1),(43,5),(57,6)],
  [(1,1),(15,4),(29,1),(43,6),(57,5)],
  [(1,1),(15,4),(29,1),(43,7),(57,4)],
  [(1,1),(15,4),(29,1),(43,8),(57,3)],
  [(1,1),(15,4),(29,2),(43,2),(57,8)],
  [(1,1),(15,4),(29,2),(43,3),(57,7)],
  [(1,1),(15,4),(29,2),(43,4),(57,6)],
  [(1,1),(15,4),(29,2),(43,5),(57,5)],
  [(1,1),(15,4),(29,2),(43,6),(57,4)],
  [(1,1),(15,4),(29,2),(43,7),(57,3)],
  [(1,1),(15,4),(29,2),(43,8),(57,2)],
  [(1,1),(15,4),(29,3),(43,2),(57,7)],
  [(1,1),(15,4),(29,3),(43,3),(57,6)],
  [(1,1),(15,4),(29,3),(43,4),(57,5)],
  [(1,1),(15,4),(29,3),(43,5),(57,4)],
  [(1,1),(15,4),(29,3),(43,6),(57,3)],
  [(1,1),(15,4),(29,3),(43,7),(57,2)],
  [(1,1),(15,4),(29,4),(43,2),(57,6)],
  [(1,1),(15,4),(29,4),(43,3),(57,5)]]
theorem lowBlock1860OK : AllSolved lowBlock1860 := by
  unfold lowBlock1860
  refine addSolved (solveProfile lowW210 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW211 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1201 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1201 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1201 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1202 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1202 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1202 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1880 : List Profile := [
  [(1,1),(15,4),(29,4),(43,4),(57,4)],
  [(1,1),(15,4),(29,4),(43,5),(57,3)],
  [(1,1),(15,4),(29,4),(43,6),(57,2)],
  [(1,1),(15,8),(29,4),(45,2),(59,2)],
  [(1,1),(15,8),(31,4),(45,2),(61,2)],
  [(1,1),(17,2),(19,1),(37,5),(55,8)],
  [(1,1),(17,2),(19,1),(37,6),(55,7)],
  [(1,1),(17,2),(19,1),(37,7),(55,6)],
  [(1,1),(17,2),(19,1),(37,8),(55,5)],
  [(1,1),(17,2),(19,2),(37,4),(55,8)],
  [(1,1),(17,2),(19,2),(37,5),(55,7)],
  [(1,1),(17,2),(19,2),(37,6),(55,6)],
  [(1,1),(17,2),(19,2),(37,7),(55,5)],
  [(1,1),(17,2),(19,2),(37,8),(55,4)],
  [(1,1),(17,2),(19,3),(37,3),(55,8)],
  [(1,1),(17,2),(19,3),(37,4),(55,7)],
  [(1,1),(17,2),(19,3),(37,5),(55,6)],
  [(1,1),(17,2),(19,3),(37,6),(55,5)],
  [(1,1),(17,2),(19,3),(37,7),(55,4)],
  [(1,1),(17,2),(19,3),(37,8),(55,3)]]
theorem lowBlock1880OK : AllSolved lowBlock1880 := by
  unfold lowBlock1880
  refine addSolved (solveProfile lowW209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW208 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW208 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1203 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1204 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1205 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1205 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1206 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1207 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1208 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1209 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1210 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1210 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1210 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1210 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1210 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1211 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1900 : List Profile := [
  [(1,1),(17,2),(19,4),(37,2),(55,8)],
  [(1,1),(17,2),(19,4),(37,3),(55,7)],
  [(1,1),(17,2),(19,4),(37,4),(55,6)],
  [(1,1),(17,2),(19,4),(37,5),(55,5)],
  [(1,1),(17,2),(19,4),(37,6),(55,4)],
  [(1,1),(17,2),(19,4),(37,7),(55,3)],
  [(1,1),(17,2),(19,4),(37,8),(55,2)],
  [(1,1),(17,2),(21,2),(37,8),(53,4)],
  [(1,1),(17,2),(25,4),(43,8),(61,2)],
  [(1,1),(17,2),(27,2),(43,8),(59,4)],
  [(1,1),(17,2),(35,2),(37,4),(55,8)],
  [(1,1),(17,3),(35,2),(37,3),(55,8)],
  [(1,1),(17,3),(35,2),(37,4),(55,7)],
  [(1,1),(17,4),(25,2),(43,8),(59,2)],
  [(1,1),(17,4),(25,4),(43,4),(51,4)],
  [(1,1),(17,4),(35,2),(37,2),(55,8)],
  [(1,1),(17,4),(35,2),(37,3),(55,7)],
  [(1,1),(17,4),(35,2),(37,4),(55,6)],
  [(1,1),(17,6),(35,4),(51,4),(59,2)],
  [(1,1),(17,7),(35,3),(51,4),(59,2)]]
theorem lowBlock1900OK : AllSolved lowBlock1900 := by
  unfold lowBlock1900
  refine addSolved (solveProfile lowW1212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1213 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1214 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1215 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1216 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1217 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1218 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1219 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1220 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW223 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1221 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1221 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1221 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1222 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1223 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1920 : List Profile := [
  [(1,1),(17,7),(35,4),(51,3),(59,2)],
  [(1,1),(17,8),(33,4),(51,2),(61,2)],
  [(1,1),(17,8),(35,2),(51,4),(59,2)],
  [(1,1),(17,8),(35,3),(51,3),(59,2)],
  [(1,1),(17,8),(35,4),(51,2),(59,2)],
  [(1,1),(19,2),(23,4),(43,8),(63,2)],
  [(1,1),(19,2),(25,2),(43,8),(61,4)],
  [(1,1),(19,2),(27,8),(47,2),(55,4)],
  [(1,1),(19,2),(29,2),(49,8),(59,4)],
  [(1,1),(19,2),(29,3),(49,7),(59,4)],
  [(1,1),(19,2),(29,3),(49,8),(59,3)],
  [(1,1),(19,2),(29,4),(49,6),(59,4)],
  [(1,1),(19,2),(29,4),(49,7),(59,3)],
  [(1,1),(19,2),(29,4),(49,8),(59,2)],
  [(1,1),(19,2),(31,4),(49,8),(61,2)],
  [(1,1),(19,4),(23,2),(43,8),(61,2)],
  [(1,1),(19,4),(29,4),(39,4),(49,4)],
  [(1,1),(19,4),(39,4),(49,4),(59,4)],
  [(1,1),(19,8),(37,4),(53,2),(57,2)],
  [(1,1),(19,8),(39,4),(51,2),(57,2)]]
theorem lowBlock1920OK : AllSolved lowBlock1920 := by
  unfold lowBlock1920
  refine addSolved (solveProfile lowW1223 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1224 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1225 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1226 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1227 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1228 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1228 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1230 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1231 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW251 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1232 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW17 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW17 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1940 : List Profile := [
  [(1,1),(21,2),(23,2),(43,8),(63,4)],
  [(1,1),(21,2),(27,8),(47,2),(53,4)],
  [(1,1),(21,2),(31,2),(43,4),(53,8)],
  [(1,1),(21,3),(23,2),(43,7),(63,4)],
  [(1,1),(21,3),(23,2),(43,8),(63,3)],
  [(1,1),(21,3),(31,2),(43,3),(53,8)],
  [(1,1),(21,3),(31,2),(43,4),(53,7)],
  [(1,1),(21,4),(23,2),(43,6),(63,4)],
  [(1,1),(21,4),(23,2),(43,7),(63,3)],
  [(1,1),(21,4),(23,2),(43,8),(63,2)],
  [(1,1),(21,4),(31,2),(43,2),(53,8)],
  [(1,1),(21,4),(31,2),(43,3),(53,7)],
  [(1,1),(21,4),(31,2),(43,4),(53,6)],
  [(1,1),(21,6),(41,2),(43,4),(63,4)],
  [(1,1),(21,7),(41,2),(43,3),(63,4)],
  [(1,1),(21,7),(41,2),(43,4),(63,3)],
  [(1,1),(21,8),(41,2),(43,2),(63,4)],
  [(1,1),(21,8),(41,2),(43,3),(63,3)],
  [(1,1),(21,8),(41,2),(43,4),(63,2)],
  [(1,1),(21,8),(41,4),(45,2),(63,2)]]
theorem lowBlock1940OK : AllSolved lowBlock1940 := by
  unfold lowBlock1940
  refine addSolved (solveProfile lowW1233 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1234 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1235 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1236 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1237 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1238 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1239 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1240 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1241 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1241 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1242 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1242 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1242 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW269 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1243 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1243 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW18 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1960 : List Profile := [
  [(1,1),(23,4),(31,2),(45,2),(53,8)],
  [(1,1),(23,4),(35,8),(57,2),(59,2)],
  [(1,1),(23,6),(35,4),(47,4),(59,2)],
  [(1,1),(23,7),(35,3),(47,4),(59,2)],
  [(1,1),(23,7),(35,4),(47,3),(59,2)],
  [(1,1),(23,8),(35,2),(47,4),(59,2)],
  [(1,1),(23,8),(35,3),(47,3),(59,2)],
  [(1,1),(23,8),(35,4),(47,2),(59,2)],
  [(1,1),(23,8),(37,2),(45,4),(59,2)],
  [(1,1),(25,2),(27,4),(51,8),(53,2)],
  [(1,1),(25,3),(27,3),(51,8),(53,2)],
  [(1,1),(25,3),(27,4),(51,7),(53,2)],
  [(1,1),(25,4),(27,2),(51,8),(53,2)],
  [(1,1),(25,4),(27,3),(51,7),(53,2)],
  [(1,1),(25,4),(27,4),(51,6),(53,2)],
  [(1,1),(25,5),(27,2),(51,7),(53,2)],
  [(1,1),(25,5),(27,3),(51,6),(53,2)],
  [(1,1),(25,5),(27,4),(51,5),(53,2)],
  [(1,1),(25,6),(27,2),(51,6),(53,2)],
  [(1,1),(25,6),(27,3),(51,5),(53,2)]]
theorem lowBlock1960OK : AllSolved lowBlock1960 := by
  unfold lowBlock1960
  refine addSolved (solveProfile lowW1244 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW273 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW276 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW277 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW277 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW19 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1245 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1246 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1247 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW280 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW280 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW278 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW281 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW281 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW281 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW284 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW284 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock1980 : List Profile := [
  [(1,1),(25,6),(27,4),(51,4),(53,2)],
  [(1,1),(25,7),(27,2),(51,5),(53,2)],
  [(1,1),(25,7),(27,3),(51,4),(53,2)],
  [(1,1),(25,7),(27,4),(51,3),(53,2)],
  [(1,1),(25,8),(27,2),(51,4),(53,2)],
  [(1,1),(25,8),(27,3),(51,3),(53,2)],
  [(1,1),(25,8),(27,4),(51,2),(53,2)],
  [(1,1),(25,8),(29,2),(49,4),(53,2)],
  [(1,1),(25,8),(49,2),(51,4),(53,2)],
  [(1,1),(27,4),(37,4),(45,4),(55,4)],
  [(1,1),(29,4),(39,4),(49,4),(59,4)],
  [(1,2),(3,2),(5,2),(61,3),(63,8)],
  [(1,2),(3,2),(5,2),(61,4),(63,7)],
  [(1,2),(3,2),(29,2),(33,7),(63,4)],
  [(1,2),(3,2),(29,2),(33,8),(63,3)],
  [(1,2),(3,2),(31,7),(35,2),(63,4)],
  [(1,2),(3,2),(31,8),(35,2),(63,3)],
  [(1,2),(3,2),(39,2),(43,7),(45,4)],
  [(1,2),(3,2),(39,2),(43,8),(45,3)],
  [(1,2),(3,2),(39,3),(43,8),(47,2)]]
theorem lowBlock1980OK : AllSolved lowBlock1980 := by
  unfold lowBlock1980
  refine addSolved (solveProfile lowW284 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW285 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW285 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW285 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW27 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1248 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1249 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1250 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1250 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1251 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1251 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1252 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1252 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1253 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1254 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1255 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2000 : List Profile := [
  [(1,2),(3,2),(39,4),(43,7),(47,2)],
  [(1,2),(3,2),(41,2),(43,7),(45,4)],
  [(1,2),(3,2),(41,2),(43,8),(45,3)],
  [(1,2),(3,2),(41,3),(43,6),(45,4)],
  [(1,2),(3,2),(41,3),(43,7),(45,3)],
  [(1,2),(3,2),(41,3),(43,8),(45,2)],
  [(1,2),(3,2),(41,4),(43,5),(45,4)],
  [(1,2),(3,2),(41,4),(43,6),(45,3)],
  [(1,2),(3,2),(41,4),(43,7),(45,2)],
  [(1,2),(3,3),(5,2),(61,2),(63,8)],
  [(1,2),(3,3),(5,2),(61,3),(63,7)],
  [(1,2),(3,3),(5,2),(61,4),(63,6)],
  [(1,2),(3,3),(39,2),(43,6),(45,4)],
  [(1,2),(3,3),(39,2),(43,7),(45,3)],
  [(1,2),(3,3),(39,2),(43,8),(45,2)],
  [(1,2),(3,4),(5,2),(61,2),(63,7)],
  [(1,2),(3,4),(5,2),(61,3),(63,6)],
  [(1,2),(3,4),(5,2),(61,4),(63,5)],
  [(1,2),(3,4),(39,2),(43,5),(45,4)],
  [(1,2),(3,4),(39,2),(43,6),(45,3)]]
theorem lowBlock2000OK : AllSolved lowBlock2000 := by
  unfold lowBlock2000
  refine addSolved (solveProfile lowW1256 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1257 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1258 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1259 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1260 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1261 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1262 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1263 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1264 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1265 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1266 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1267 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1268 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1268 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1268 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1269 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1270 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1271 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1272 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1272 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2020 : List Profile := [
  [(1,2),(3,4),(39,2),(43,7),(45,2)],
  [(1,2),(3,5),(5,4),(7,4),(9,2)],
  [(1,2),(3,6),(5,3),(7,4),(9,2)],
  [(1,2),(3,6),(5,4),(7,3),(9,2)],
  [(1,2),(3,7),(5,2),(7,4),(9,2)],
  [(1,2),(3,7),(5,3),(7,3),(9,2)],
  [(1,2),(3,7),(5,4),(7,2),(9,2)],
  [(1,2),(3,7),(5,4),(9,2),(11,2)],
  [(1,2),(3,7),(7,4),(9,2),(13,2)],
  [(1,2),(3,8),(5,2),(7,3),(9,2)],
  [(1,2),(3,8),(5,3),(7,2),(9,2)],
  [(1,2),(3,8),(5,3),(9,2),(11,2)],
  [(1,2),(3,8),(7,3),(9,2),(13,2)],
  [(1,2),(5,2),(29,2),(33,7),(61,4)],
  [(1,2),(5,2),(29,2),(33,8),(61,3)],
  [(1,2),(5,2),(31,7),(35,2),(61,4)],
  [(1,2),(5,2),(31,8),(35,2),(61,3)],
  [(1,2),(5,2),(35,2),(41,7),(47,4)],
  [(1,2),(5,2),(35,2),(41,8),(47,3)],
  [(1,2),(5,2),(37,2),(41,7),(45,4)]]
theorem lowBlock2020OK : AllSolved lowBlock2020 := by
  unfold lowBlock2020
  refine addSolved (solveProfile lowW1272 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1273 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1274 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1274 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW346 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW346 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW346 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW347 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW346 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW348 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW348 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW349 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW348 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1275 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1275 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1276 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1276 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1277 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1277 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1278 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2040 : List Profile := [
  [(1,2),(5,2),(37,2),(41,8),(45,3)],
  [(1,2),(5,2),(37,3),(43,8),(49,2)],
  [(1,2),(5,2),(37,4),(43,7),(49,2)],
  [(1,2),(5,2),(39,2),(43,7),(47,4)],
  [(1,2),(5,2),(39,2),(43,8),(47,3)],
  [(1,2),(5,3),(37,2),(43,8),(47,2)],
  [(1,2),(5,4),(37,2),(43,7),(47,2)],
  [(1,2),(5,7),(9,4),(15,2),(19,2)],
  [(1,2),(5,7),(11,4),(15,2),(21,2)],
  [(1,2),(5,8),(9,3),(15,2),(19,2)],
  [(1,2),(5,8),(11,3),(15,2),(21,2)],
  [(1,2),(7,2),(37,2),(43,7),(49,4)],
  [(1,2),(7,2),(37,2),(43,8),(49,3)],
  [(1,2),(7,2),(37,3),(45,8),(53,2)],
  [(1,2),(7,2),(37,4),(45,7),(53,2)],
  [(1,2),(7,3),(35,2),(43,8),(49,2)],
  [(1,2),(7,4),(35,2),(43,7),(49,2)],
  [(1,2),(7,7),(15,4),(21,2),(29,2)],
  [(1,2),(7,8),(15,3),(21,2),(29,2)],
  [(1,2),(9,2),(11,2),(49,3),(59,8)]]
theorem lowBlock2040OK : AllSolved lowBlock2040 := by
  unfold lowBlock2040
  refine addSolved (solveProfile lowW1278 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1279 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1280 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1281 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1281 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1282 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1283 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW376 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW377 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW379 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW380 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1284 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1284 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1285 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1286 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1287 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1288 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW400 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1289 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2060 : List Profile := [
  [(1,2),(9,2),(11,2),(49,4),(59,7)],
  [(1,2),(9,2),(19,2),(49,3),(59,8)],
  [(1,2),(9,2),(19,2),(49,4),(59,7)],
  [(1,2),(9,2),(35,2),(43,7),(51,4)],
  [(1,2),(9,2),(35,2),(43,8),(51,3)],
  [(1,2),(9,3),(19,2),(49,3),(59,7)],
  [(1,2),(9,3),(19,2),(49,4),(59,6)],
  [(1,2),(9,4),(19,2),(49,3),(59,6)],
  [(1,2),(9,4),(19,2),(49,4),(59,5)],
  [(1,2),(9,7),(17,4),(27,2),(35,2)],
  [(1,2),(9,7),(19,4),(27,2),(37,2)],
  [(1,2),(9,8),(17,3),(27,2),(35,2)],
  [(1,2),(9,8),(19,3),(27,2),(37,2)],
  [(1,2),(11,2),(23,3),(35,6),(59,4)],
  [(1,2),(11,2),(23,3),(35,7),(59,3)],
  [(1,2),(11,2),(23,3),(35,8),(59,2)],
  [(1,2),(11,2),(23,4),(35,5),(59,4)],
  [(1,2),(11,2),(23,4),(35,6),(59,3)],
  [(1,2),(11,2),(23,4),(35,7),(59,2)],
  [(1,2),(11,3),(23,3),(35,5),(59,4)]]
theorem lowBlock2060OK : AllSolved lowBlock2060 := by
  unfold lowBlock2060
  refine addSolved (solveProfile lowW1290 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1291 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1292 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1293 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1293 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1294 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW408 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1295 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1295 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW415 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW416 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW418 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1296 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1297 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1297 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1298 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1298 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1298 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1299 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2080 : List Profile := [
  [(1,2),(11,3),(23,3),(35,6),(59,3)],
  [(1,2),(11,3),(23,3),(35,7),(59,2)],
  [(1,2),(11,3),(23,4),(35,4),(47,4)],
  [(1,2),(11,3),(23,4),(35,4),(59,4)],
  [(1,2),(11,3),(23,4),(35,5),(59,3)],
  [(1,2),(11,3),(23,4),(35,6),(59,2)],
  [(1,2),(11,3),(23,4),(47,4),(59,4)],
  [(1,2),(11,4),(23,3),(35,4),(47,4)],
  [(1,2),(11,4),(23,3),(35,4),(59,4)],
  [(1,2),(11,4),(23,3),(35,5),(59,3)],
  [(1,2),(11,4),(23,3),(35,6),(59,2)],
  [(1,2),(11,4),(23,3),(47,4),(59,4)],
  [(1,2),(11,4),(23,4),(35,3),(47,4)],
  [(1,2),(11,4),(23,4),(35,3),(59,4)],
  [(1,2),(11,4),(23,4),(35,4),(47,3)],
  [(1,2),(11,4),(23,4),(35,4),(59,3)],
  [(1,2),(11,4),(23,4),(35,5),(59,2)],
  [(1,2),(11,4),(23,4),(47,3),(59,4)],
  [(1,2),(11,4),(23,4),(47,4),(59,3)],
  [(1,2),(11,7),(23,4),(33,2),(45,2)]]
theorem lowBlock2080OK : AllSolved lowBlock2080 := by
  unfold lowBlock2080
  refine addSolved (solveProfile lowW1299 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1299 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1300 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1301 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1301 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1301 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW452 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2100 : List Profile := [
  [(1,2),(11,8),(23,3),(33,2),(45,2)],
  [(1,2),(13,2),(23,3),(35,6),(57,4)],
  [(1,2),(13,2),(23,3),(35,7),(57,3)],
  [(1,2),(13,2),(23,4),(35,5),(57,4)],
  [(1,2),(13,2),(23,4),(35,6),(57,3)],
  [(1,2),(13,2),(29,2),(43,7),(57,4)],
  [(1,2),(13,2),(29,2),(43,8),(57,3)],
  [(1,2),(13,2),(29,3),(43,6),(57,4)],
  [(1,2),(13,2),(29,3),(43,7),(57,3)],
  [(1,2),(13,2),(29,4),(43,5),(57,4)],
  [(1,2),(13,2),(29,4),(43,6),(57,3)],
  [(1,2),(13,2),(29,7),(41,2),(57,4)],
  [(1,2),(13,2),(29,8),(41,2),(57,3)],
  [(1,2),(13,2),(33,3),(47,8),(61,2)],
  [(1,2),(13,2),(33,4),(47,7),(61,2)],
  [(1,2),(13,3),(25,4),(39,4),(51,4)],
  [(1,2),(13,4),(25,3),(39,4),(51,4)],
  [(1,2),(13,4),(25,4),(39,3),(51,4)],
  [(1,2),(13,4),(25,4),(39,4),(51,3)],
  [(1,2),(13,5),(25,2),(39,4),(51,4)]]
theorem lowBlock2100OK : AllSolved lowBlock2100 := by
  unfold lowBlock2100
  refine addSolved (solveProfile lowW455 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1302 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1302 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1303 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1303 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1304 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1305 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1306 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1306 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1307 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1307 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1308 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1308 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1309 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1310 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1311 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1312 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1312 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1312 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1313 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2120 : List Profile := [
  [(1,2),(13,5),(25,3),(39,3),(51,4)],
  [(1,2),(13,5),(25,3),(39,4),(51,3)],
  [(1,2),(13,5),(25,4),(39,2),(51,4)],
  [(1,2),(13,5),(25,4),(39,3),(51,3)],
  [(1,2),(13,6),(25,2),(39,3),(51,4)],
  [(1,2),(13,6),(25,2),(39,4),(51,3)],
  [(1,2),(13,6),(25,3),(39,2),(51,4)],
  [(1,2),(13,6),(25,3),(39,3),(51,3)],
  [(1,2),(13,6),(25,4),(39,2),(51,3)],
  [(1,2),(13,7),(25,2),(39,2),(51,4)],
  [(1,2),(13,7),(25,2),(39,3),(51,3)],
  [(1,2),(13,7),(25,3),(39,2),(51,3)],
  [(1,2),(13,8),(25,2),(39,2),(51,3)],
  [(1,2),(15,2),(29,2),(43,3),(57,8)],
  [(1,2),(15,2),(29,2),(43,4),(57,7)],
  [(1,2),(15,2),(29,2),(43,5),(57,6)],
  [(1,2),(15,2),(29,2),(43,6),(57,5)],
  [(1,2),(15,2),(29,2),(43,7),(57,4)],
  [(1,2),(15,2),(29,2),(43,8),(57,3)],
  [(1,2),(15,2),(29,3),(43,3),(57,7)]]
theorem lowBlock2120OK : AllSolved lowBlock2120 := by
  unfold lowBlock2120
  refine addSolved (solveProfile lowW1314 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1313 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1314 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1314 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1315 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1315 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1315 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1315 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1316 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW490 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW490 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW490 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW493 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1317 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1318 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1319 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1319 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1319 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1319 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1320 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2140 : List Profile := [
  [(1,2),(15,2),(29,3),(43,4),(57,6)],
  [(1,2),(15,2),(29,3),(43,5),(57,5)],
  [(1,2),(15,2),(29,3),(43,6),(57,4)],
  [(1,2),(15,2),(29,3),(43,7),(57,3)],
  [(1,2),(15,2),(29,4),(43,3),(57,6)],
  [(1,2),(15,2),(29,4),(43,4),(57,5)],
  [(1,2),(15,2),(29,4),(43,5),(57,4)],
  [(1,2),(15,2),(29,4),(43,6),(57,3)],
  [(1,2),(15,3),(29,2),(43,3),(57,7)],
  [(1,2),(15,3),(29,2),(43,4),(57,6)],
  [(1,2),(15,3),(29,2),(43,5),(57,5)],
  [(1,2),(15,3),(29,2),(43,6),(57,4)],
  [(1,2),(15,3),(29,2),(43,7),(57,3)],
  [(1,2),(15,3),(29,3),(43,3),(57,6)],
  [(1,2),(15,3),(29,3),(43,4),(57,5)],
  [(1,2),(15,3),(29,3),(43,5),(57,4)],
  [(1,2),(15,3),(29,3),(43,6),(57,3)],
  [(1,2),(15,3),(29,4),(43,3),(57,5)],
  [(1,2),(15,3),(29,4),(43,4),(57,4)],
  [(1,2),(15,3),(29,4),(43,5),(57,3)]]
theorem lowBlock2140OK : AllSolved lowBlock2140 := by
  unfold lowBlock2140
  refine addSolved (solveProfile lowW1320 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1320 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1320 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1321 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1322 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1322 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1323 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1323 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1324 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW503 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW504 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW505 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW506 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1325 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1325 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1326 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1326 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW502 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW501 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW501 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2160 : List Profile := [
  [(1,2),(15,4),(29,2),(43,3),(57,6)],
  [(1,2),(15,4),(29,2),(43,4),(57,5)],
  [(1,2),(15,4),(29,2),(43,5),(57,4)],
  [(1,2),(15,4),(29,2),(43,6),(57,3)],
  [(1,2),(15,4),(29,3),(43,3),(57,5)],
  [(1,2),(15,4),(29,3),(43,4),(57,4)],
  [(1,2),(15,4),(29,3),(43,5),(57,3)],
  [(1,2),(15,4),(29,4),(43,3),(57,4)],
  [(1,2),(15,4),(29,4),(43,4),(57,3)],
  [(1,1),(3,2),(39,2),(41,4),(43,4),(45,4)],
  [(1,1),(3,4),(5,2),(59,2),(61,4),(63,4)],
  [(1,1),(3,4),(5,4),(7,4),(9,2),(11,2)],
  [(1,1),(7,2),(15,4),(23,4),(45,2),(53,4)],
  [(1,1),(7,3),(15,4),(23,4),(31,1),(45,4)],
  [(1,1),(7,4),(15,3),(23,4),(31,1),(45,4)],
  [(1,1),(7,4),(15,4),(23,2),(37,2),(45,4)],
  [(1,1),(7,4),(15,4),(23,3),(31,1),(45,4)],
  [(1,1),(7,4),(15,4),(23,4),(31,1),(45,3)],
  [(1,1),(9,1),(19,3),(29,4),(39,4),(49,4)],
  [(1,1),(9,1),(19,4),(29,3),(39,4),(49,4)]]
theorem lowBlock2160OK : AllSolved lowBlock2160 := by
  unfold lowBlock2160
  refine addSolved (solveProfile lowW510 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW510 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1327 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1327 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW509 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW509 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW509 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW509 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW509 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1328 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1329 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1330 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1331 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1332 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1333 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1334 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1333 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1333 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1335 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1336 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2180 : List Profile := [
  [(1,1),(9,1),(19,4),(29,4),(39,3),(49,4)],
  [(1,1),(9,1),(19,4),(29,4),(39,4),(49,3)],
  [(1,1),(9,1),(29,3),(39,4),(49,4),(59,4)],
  [(1,1),(9,1),(29,4),(39,3),(49,4),(59,4)],
  [(1,1),(9,1),(29,4),(39,4),(49,3),(59,4)],
  [(1,1),(9,1),(29,4),(39,4),(49,4),(59,3)],
  [(1,1),(9,2),(17,4),(25,2),(43,4),(51,4)],
  [(1,1),(9,2),(17,4),(43,4),(51,4),(59,2)],
  [(1,1),(9,2),(19,2),(29,4),(39,4),(49,4)],
  [(1,1),(9,2),(19,2),(29,4),(39,4),(59,4)],
  [(1,1),(9,2),(19,2),(29,4),(49,4),(59,4)],
  [(1,1),(9,2),(19,2),(39,4),(49,4),(59,4)],
  [(1,1),(9,2),(19,3),(29,3),(39,4),(49,4)],
  [(1,1),(9,2),(19,3),(29,4),(39,3),(49,4)],
  [(1,1),(9,2),(19,3),(29,4),(39,4),(49,3)],
  [(1,1),(9,2),(19,4),(29,2),(39,4),(49,4)],
  [(1,1),(9,2),(19,4),(29,3),(39,3),(49,4)],
  [(1,1),(9,2),(19,4),(29,3),(39,4),(49,3)],
  [(1,1),(9,2),(19,4),(29,4),(39,2),(49,4)],
  [(1,1),(9,2),(19,4),(29,4),(39,3),(49,3)]]
theorem lowBlock2180OK : AllSolved lowBlock2180 := by
  unfold lowBlock2180
  refine addSolved (solveProfile lowW1336 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1336 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1337 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1338 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1338 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1338 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1339 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1339 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1340 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1340 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1341 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1342 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1343 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1344 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1344 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1345 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1346 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1345 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1346 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1346 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2200 : List Profile := [
  [(1,1),(9,2),(19,4),(29,4),(39,4),(49,2)],
  [(1,1),(9,2),(25,4),(43,4),(51,4),(59,2)],
  [(1,1),(9,2),(27,4),(37,4),(45,2),(55,4)],
  [(1,1),(9,2),(29,2),(39,4),(49,4),(59,4)],
  [(1,1),(9,2),(29,3),(39,3),(49,4),(59,4)],
  [(1,1),(9,2),(29,3),(39,4),(49,3),(59,4)],
  [(1,1),(9,2),(29,3),(39,4),(49,4),(59,3)],
  [(1,1),(9,2),(29,4),(39,2),(49,4),(59,4)],
  [(1,1),(9,2),(29,4),(39,3),(49,3),(59,4)],
  [(1,1),(9,2),(29,4),(39,3),(49,4),(59,3)],
  [(1,1),(9,2),(29,4),(39,4),(49,2),(59,4)],
  [(1,1),(9,2),(29,4),(39,4),(49,3),(59,3)],
  [(1,1),(9,2),(29,4),(39,4),(49,4),(59,2)],
  [(1,1),(9,3),(17,3),(25,2),(43,4),(51,4)],
  [(1,1),(9,3),(17,3),(43,4),(51,4),(59,2)],
  [(1,1),(9,3),(17,4),(25,1),(43,4),(51,4)],
  [(1,1),(9,3),(17,4),(25,2),(43,3),(51,4)],
  [(1,1),(9,3),(17,4),(25,2),(43,4),(51,3)],
  [(1,1),(9,3),(17,4),(43,3),(51,4),(59,2)],
  [(1,1),(9,3),(17,4),(43,4),(51,3),(59,2)]]
theorem lowBlock2200OK : AllSolved lowBlock2200 := by
  unfold lowBlock2200
  refine addSolved (solveProfile lowW1345 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1347 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1348 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1349 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1350 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1350 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1350 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1351 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1351 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1351 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1352 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1352 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1352 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1353 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1354 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1355 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1355 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1355 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1355 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1355 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2220 : List Profile := [
  [(1,1),(9,3),(17,4),(43,4),(51,4),(59,1)],
  [(1,1),(9,3),(27,3),(37,4),(45,2),(55,4)],
  [(1,1),(9,3),(27,4),(37,3),(45,2),(55,4)],
  [(1,1),(9,3),(27,4),(37,4),(45,1),(55,4)],
  [(1,1),(9,3),(27,4),(37,4),(45,2),(55,3)],
  [(1,1),(9,3),(27,4),(37,4),(55,4),(63,1)],
  [(1,1),(9,4),(17,2),(25,2),(43,4),(51,4)],
  [(1,1),(9,4),(17,2),(43,4),(51,4),(59,2)],
  [(1,1),(9,4),(17,3),(25,1),(43,4),(51,4)],
  [(1,1),(9,4),(17,3),(25,2),(43,3),(51,4)],
  [(1,1),(9,4),(17,3),(25,2),(43,4),(51,3)],
  [(1,1),(9,4),(17,3),(43,3),(51,4),(59,2)],
  [(1,1),(9,4),(17,3),(43,4),(51,3),(59,2)],
  [(1,1),(9,4),(17,3),(43,4),(51,4),(59,1)],
  [(1,1),(9,4),(17,4),(25,1),(43,3),(51,4)],
  [(1,1),(9,4),(17,4),(25,1),(43,4),(51,3)],
  [(1,1),(9,4),(17,4),(25,2),(43,2),(51,4)],
  [(1,1),(9,4),(17,4),(25,2),(43,3),(51,3)],
  [(1,1),(9,4),(17,4),(25,2),(43,4),(51,2)],
  [(1,1),(9,4),(17,4),(43,2),(51,4),(59,2)]]
theorem lowBlock2220OK : AllSolved lowBlock2220 := by
  unfold lowBlock2220
  refine addSolved (solveProfile lowW1355 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1356 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1357 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1356 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1357 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1356 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2240 : List Profile := [
  [(1,1),(9,4),(17,4),(43,3),(51,3),(59,2)],
  [(1,1),(9,4),(17,4),(43,3),(51,4),(59,1)],
  [(1,1),(9,4),(17,4),(43,4),(51,2),(59,2)],
  [(1,1),(9,4),(17,4),(43,4),(51,3),(59,1)],
  [(1,1),(9,4),(19,2),(27,4),(45,2),(55,4)],
  [(1,1),(9,4),(27,2),(37,4),(45,2),(55,4)],
  [(1,1),(9,4),(27,3),(37,3),(45,2),(55,4)],
  [(1,1),(9,4),(27,3),(37,4),(45,1),(55,4)],
  [(1,1),(9,4),(27,3),(37,4),(45,2),(55,3)],
  [(1,1),(9,4),(27,3),(37,4),(55,4),(63,1)],
  [(1,1),(9,4),(27,4),(37,2),(45,2),(55,4)],
  [(1,1),(9,4),(27,4),(37,3),(45,1),(55,4)],
  [(1,1),(9,4),(27,4),(37,3),(45,2),(55,3)],
  [(1,1),(9,4),(27,4),(37,4),(45,1),(55,3)],
  [(1,1),(9,4),(27,4),(37,4),(45,2),(55,2)],
  [(1,1),(11,1),(19,3),(39,4),(49,4),(59,4)],
  [(1,1),(11,1),(19,4),(39,3),(49,4),(59,4)],
  [(1,1),(11,1),(19,4),(39,4),(49,3),(59,4)],
  [(1,1),(11,1),(19,4),(39,4),(49,4),(59,3)],
  [(1,1),(11,2),(21,4),(33,2),(43,4),(53,4)]]
theorem lowBlock2240OK : AllSolved lowBlock2240 := by
  unfold lowBlock2240
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1102 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1358 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1359 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1360 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1360 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1360 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1360 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1107 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1107 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1107 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1107 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1107 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1361 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1362 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1362 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1362 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1363 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2260 : List Profile := [
  [(1,1),(11,2),(23,4),(35,4),(47,4),(59,2)],
  [(1,1),(11,3),(21,4),(31,1),(43,4),(53,4)],
  [(1,1),(11,3),(21,4),(33,1),(43,4),(53,4)],
  [(1,1),(11,3),(21,4),(43,4),(53,4),(63,1)],
  [(1,1),(11,3),(23,3),(35,4),(47,4),(59,2)],
  [(1,1),(11,3),(23,4),(35,3),(47,4),(59,2)],
  [(1,1),(11,3),(23,4),(35,4),(47,3),(59,2)],
  [(1,1),(11,3),(23,4),(35,4),(47,4),(59,1)],
  [(1,1),(11,4),(21,3),(31,1),(43,4),(53,4)],
  [(1,1),(11,4),(21,3),(43,4),(53,4),(63,1)],
  [(1,1),(11,4),(21,4),(31,1),(43,4),(53,3)],
  [(1,1),(11,4),(21,4),(31,2),(43,4),(53,2)],
  [(1,1),(11,4),(23,2),(35,4),(47,4),(59,2)],
  [(1,1),(11,4),(23,3),(35,3),(47,4),(59,2)],
  [(1,1),(11,4),(23,3),(35,4),(47,3),(59,2)],
  [(1,1),(11,4),(23,3),(35,4),(47,4),(59,1)],
  [(1,1),(11,4),(23,4),(35,2),(47,4),(59,2)],
  [(1,1),(11,4),(23,4),(35,3),(47,3),(59,2)],
  [(1,1),(11,4),(23,4),(35,3),(47,4),(59,1)],
  [(1,1),(11,4),(23,4),(35,4),(47,2),(59,2)]]
theorem lowBlock2260OK : AllSolved lowBlock2260 := by
  unfold lowBlock2260
  refine addSolved (solveProfile lowW1364 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1365 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1365 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1365 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1366 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1367 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1367 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1367 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1130 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2280 : List Profile := [
  [(1,1),(11,4),(23,4),(35,4),(47,3),(59,1)],
  [(1,1),(13,2),(15,2),(29,4),(43,4),(57,4)],
  [(1,1),(13,2),(15,3),(29,3),(43,4),(57,4)],
  [(1,1),(13,2),(15,3),(29,4),(43,3),(57,4)],
  [(1,1),(13,2),(15,3),(29,4),(43,4),(57,3)],
  [(1,1),(13,2),(15,4),(29,2),(43,4),(57,4)],
  [(1,1),(13,2),(15,4),(29,3),(43,3),(57,4)],
  [(1,1),(13,2),(15,4),(29,3),(43,4),(57,3)],
  [(1,1),(13,2),(15,4),(29,4),(43,2),(57,4)],
  [(1,1),(13,2),(15,4),(29,4),(43,3),(57,3)],
  [(1,1),(13,2),(15,4),(29,4),(43,4),(57,2)],
  [(1,1),(13,2),(25,4),(39,4),(51,4),(63,2)],
  [(1,1),(13,3),(25,3),(39,4),(51,4),(63,2)],
  [(1,1),(13,3),(25,4),(39,3),(51,4),(63,2)],
  [(1,1),(13,3),(25,4),(39,4),(51,3),(63,2)],
  [(1,1),(13,3),(25,4),(39,4),(51,4),(63,1)],
  [(1,1),(13,4),(25,2),(39,4),(51,4),(63,2)],
  [(1,1),(13,4),(25,3),(39,3),(51,4),(63,2)],
  [(1,1),(13,4),(25,3),(39,4),(51,3),(63,2)],
  [(1,1),(13,4),(25,3),(39,4),(51,4),(63,1)]]
theorem lowBlock2280OK : AllSolved lowBlock2280 := by
  unfold lowBlock2280
  refine addSolved (solveProfile lowW1133 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1368 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1144 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1145 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1369 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1370 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1371 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1370 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1371 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1372 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1159 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2300 : List Profile := [
  [(1,1),(13,4),(25,4),(39,2),(51,4),(63,2)],
  [(1,1),(13,4),(25,4),(39,3),(51,3),(63,2)],
  [(1,1),(13,4),(25,4),(39,4),(51,2),(63,2)],
  [(1,1),(15,3),(27,1),(29,4),(43,4),(57,4)],
  [(1,1),(15,4),(27,1),(29,3),(43,4),(57,4)],
  [(1,1),(15,4),(27,1),(29,4),(43,3),(57,4)],
  [(1,1),(15,4),(27,1),(29,4),(43,4),(57,3)],
  [(1,1),(17,2),(19,4),(35,2),(37,4),(55,4)],
  [(1,1),(17,4),(25,2),(43,4),(51,4),(59,2)],
  [(1,1),(19,2),(29,2),(39,4),(49,4),(59,4)],
  [(1,1),(19,2),(29,3),(39,3),(49,4),(59,4)],
  [(1,1),(19,2),(29,3),(39,4),(49,3),(59,4)],
  [(1,1),(19,2),(29,3),(39,4),(49,4),(59,3)],
  [(1,1),(19,2),(29,4),(39,2),(49,4),(59,4)],
  [(1,1),(19,2),(29,4),(39,3),(49,3),(59,4)],
  [(1,1),(19,2),(29,4),(39,3),(49,4),(59,3)],
  [(1,1),(19,2),(29,4),(39,4),(49,2),(59,4)],
  [(1,1),(19,2),(29,4),(39,4),(49,3),(59,3)],
  [(1,1),(19,2),(29,4),(39,4),(49,4),(59,2)],
  [(1,1),(21,4),(23,2),(41,2),(43,4),(63,4)]]
theorem lowBlock2300OK : AllSolved lowBlock2300 := by
  unfold lowBlock2300
  refine addSolved (solveProfile lowW1159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1159 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1373 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1374 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1374 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1374 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1212 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1220 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1375 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1376 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1376 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1375 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1229 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1377 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1377 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1377 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1240 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2320 : List Profile := [
  [(1,1),(25,4),(27,4),(49,2),(51,4),(53,2)],
  [(1,2),(3,2),(39,2),(41,3),(43,4),(45,4)],
  [(1,2),(3,2),(39,2),(41,4),(43,3),(45,4)],
  [(1,2),(3,2),(39,2),(41,4),(43,4),(45,3)],
  [(1,2),(3,3),(5,2),(59,2),(61,4),(63,4)],
  [(1,2),(3,3),(5,4),(7,4),(9,2),(11,2)],
  [(1,2),(3,4),(5,2),(59,2),(61,3),(63,4)],
  [(1,2),(3,4),(5,2),(59,2),(61,4),(63,3)],
  [(1,2),(3,4),(5,3),(7,4),(9,2),(11,2)],
  [(1,2),(3,4),(5,4),(7,3),(9,2),(11,2)],
  [(1,2),(11,2),(23,3),(35,4),(47,4),(59,2)],
  [(1,2),(11,2),(23,4),(35,3),(47,4),(59,2)],
  [(1,2),(11,2),(23,4),(35,4),(47,3),(59,2)],
  [(1,2),(11,3),(23,3),(35,3),(47,4),(59,2)],
  [(1,2),(11,3),(23,3),(35,4),(47,3),(59,2)],
  [(1,2),(11,3),(23,4),(35,3),(47,3),(59,2)],
  [(1,2),(11,3),(23,4),(35,4),(47,2),(59,2)],
  [(1,2),(11,4),(23,3),(35,3),(47,3),(59,2)],
  [(1,2),(11,4),(23,3),(35,4),(47,2),(59,2)],
  [(1,2),(11,4),(23,4),(35,3),(47,2),(59,2)]]
theorem lowBlock2320OK : AllSolved lowBlock2320 := by
  unfold lowBlock2320
  refine addSolved (solveProfile lowW278 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1378 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1379 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1380 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1381 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1382 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1383 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1384 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1385 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1386 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1387 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1388 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1388 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1389 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1389 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1300 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW432 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2340 : List Profile := [
  [(1,2),(13,3),(25,2),(39,4),(51,4),(63,2)],
  [(1,2),(13,3),(25,3),(39,3),(51,4),(63,2)],
  [(1,2),(13,3),(25,3),(39,4),(51,3),(63,2)],
  [(1,2),(13,3),(25,4),(39,2),(51,4),(63,2)],
  [(1,2),(13,4),(25,2),(39,3),(51,4),(63,2)],
  [(1,3),(3,1),(39,1),(41,3),(43,4),(45,4),(47,1)],
  [(1,3),(3,1),(39,1),(41,4),(43,3),(45,4),(47,1)],
  [(1,3),(3,1),(39,1),(41,4),(43,4),(45,3),(47,1)],
  [(1,3),(3,1),(39,2),(41,2),(43,4),(45,4),(47,1)],
  [(1,3),(3,1),(39,2),(41,3),(43,3),(45,4),(47,1)],
  [(1,3),(3,1),(39,2),(41,3),(43,4),(45,3),(47,1)],
  [(1,3),(3,1),(39,2),(41,4),(43,2),(45,4),(47,1)],
  [(1,3),(3,1),(39,2),(41,4),(43,3),(45,3),(47,1)],
  [(1,3),(3,1),(39,2),(41,4),(43,4),(45,2),(47,1)],
  [(1,3),(3,2),(39,1),(41,2),(43,4),(45,4),(47,1)],
  [(1,3),(3,2),(39,1),(41,3),(43,3),(45,4),(47,1)],
  [(1,3),(3,2),(39,1),(41,3),(43,4),(45,3),(47,1)],
  [(1,3),(3,2),(39,1),(41,4),(43,2),(45,4),(47,1)],
  [(1,3),(3,2),(39,1),(41,4),(43,3),(45,3),(47,1)],
  [(1,3),(3,2),(39,1),(41,4),(43,4),(45,2),(47,1)]]
theorem lowBlock2340OK : AllSolved lowBlock2340 := by
  unfold lowBlock2340
  refine addSolved (solveProfile lowW1390 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1391 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1392 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1393 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1394 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1395 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1396 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1397 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1398 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1399 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1400 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1401 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1402 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1402 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2360 : List Profile := [
  [(1,3),(3,2),(39,2),(41,1),(43,4),(45,4),(47,1)],
  [(1,3),(3,2),(39,2),(41,2),(43,3),(45,4),(47,1)],
  [(1,3),(3,2),(39,2),(41,2),(43,4),(45,3),(47,1)],
  [(1,3),(3,2),(39,2),(41,3),(43,2),(45,4),(47,1)],
  [(1,3),(3,2),(39,2),(41,3),(43,3),(45,3),(47,1)],
  [(1,3),(3,2),(39,2),(41,3),(43,4),(45,2),(47,1)],
  [(1,3),(3,2),(39,2),(41,4),(43,1),(45,4),(47,1)],
  [(1,3),(3,2),(39,2),(41,4),(43,2),(45,3),(47,1)],
  [(1,3),(3,2),(39,2),(41,4),(43,3),(45,2),(47,1)],
  [(1,3),(3,2),(39,2),(41,4),(43,4),(45,1),(47,1)],
  [(1,4),(3,1),(39,1),(41,2),(43,4),(45,4),(47,1)],
  [(1,4),(3,1),(39,1),(41,3),(43,3),(45,4),(47,1)],
  [(1,4),(3,1),(39,1),(41,3),(43,4),(45,3),(47,1)],
  [(1,4),(3,1),(39,1),(41,4),(43,2),(45,4),(47,1)],
  [(1,4),(3,1),(39,1),(41,4),(43,3),(45,3),(47,1)],
  [(1,4),(3,1),(39,1),(41,4),(43,4),(45,2),(47,1)],
  [(1,4),(3,1),(39,2),(41,1),(43,4),(45,4),(47,1)],
  [(1,4),(3,1),(39,2),(41,2),(43,3),(45,4),(47,1)],
  [(1,4),(3,1),(39,2),(41,2),(43,4),(45,3),(47,1)],
  [(1,4),(3,1),(39,2),(41,3),(43,2),(45,4),(47,1)]]
theorem lowBlock2360OK : AllSolved lowBlock2360 := by
  unfold lowBlock2360
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1406 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1406 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2380 : List Profile := [
  [(1,4),(3,1),(39,2),(41,3),(43,3),(45,3),(47,1)],
  [(1,4),(3,1),(39,2),(41,3),(43,4),(45,2),(47,1)],
  [(1,4),(3,1),(39,2),(41,4),(43,1),(45,4),(47,1)],
  [(1,4),(3,1),(39,2),(41,4),(43,2),(45,3),(47,1)],
  [(1,4),(3,1),(39,2),(41,4),(43,3),(45,2),(47,1)],
  [(1,4),(3,1),(39,2),(41,4),(43,4),(45,1),(47,1)],
  [(1,4),(3,2),(39,1),(41,1),(43,4),(45,4),(47,1)],
  [(1,4),(3,2),(39,1),(41,2),(43,3),(45,4),(47,1)],
  [(1,4),(3,2),(39,1),(41,2),(43,4),(45,3),(47,1)],
  [(1,4),(3,2),(39,1),(41,3),(43,2),(45,4),(47,1)],
  [(1,4),(3,2),(39,1),(41,3),(43,3),(45,3),(47,1)],
  [(1,4),(3,2),(39,1),(41,3),(43,4),(45,2),(47,1)],
  [(1,4),(3,2),(39,1),(41,4),(43,1),(45,4),(47,1)],
  [(1,4),(3,2),(39,1),(41,4),(43,2),(45,3),(47,1)],
  [(1,4),(3,2),(39,1),(41,4),(43,3),(45,2),(47,1)],
  [(1,4),(3,2),(39,1),(41,4),(43,4),(45,1),(47,1)],
  [(1,4),(3,2),(39,2),(41,1),(43,3),(45,4),(47,1)],
  [(1,4),(3,2),(39,2),(41,1),(43,4),(45,3),(47,1)],
  [(1,4),(3,2),(39,2),(41,2),(43,2),(45,4),(47,1)],
  [(1,4),(3,2),(39,2),(41,2),(43,3),(45,3),(47,1)]]
theorem lowBlock2380OK : AllSolved lowBlock2380 := by
  unfold lowBlock2380
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1406 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1406 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1407 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1407 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1407 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1407 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1408 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1408 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1408 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2400 : List Profile := [
  [(1,4),(3,2),(39,2),(41,2),(43,4),(45,2),(47,1)],
  [(1,4),(3,2),(39,2),(41,3),(43,1),(45,4),(47,1)],
  [(1,4),(3,2),(39,2),(41,3),(43,2),(45,3),(47,1)],
  [(1,4),(3,2),(39,2),(41,3),(43,3),(45,2),(47,1)],
  [(1,4),(3,2),(39,2),(41,3),(43,4),(45,1),(47,1)],
  [(1,4),(3,2),(39,2),(41,4),(43,1),(45,3),(47,1)],
  [(1,4),(3,2),(39,2),(41,4),(43,2),(45,2),(47,1)],
  [(1,4),(3,2),(39,2),(41,4),(43,3),(45,1),(47,1)],
  [(1,3),(3,1),(31,2),(33,4),(35,2),(61,1),(63,4)],
  [(1,3),(3,1),(31,3),(33,4),(35,1),(61,1),(63,4)],
  [(1,3),(3,1),(31,4),(33,3),(35,1),(61,1),(63,4)],
  [(1,3),(3,1),(31,4),(33,4),(35,1),(61,1),(63,3)],
  [(1,4),(3,1),(31,1),(33,4),(35,2),(61,1),(63,4)],
  [(1,4),(3,1),(31,2),(33,3),(35,2),(61,1),(63,4)],
  [(1,4),(3,1),(31,2),(33,4),(35,1),(61,1),(63,4)],
  [(1,4),(3,1),(31,2),(33,4),(35,2),(61,1),(63,3)],
  [(1,4),(3,1),(31,3),(33,3),(35,1),(61,1),(63,4)],
  [(1,4),(3,1),(31,3),(33,4),(35,1),(61,1),(63,3)],
  [(1,4),(3,1),(31,4),(33,2),(35,1),(61,1),(63,4)],
  [(1,4),(3,1),(31,4),(33,3),(35,1),(61,1),(63,3)]]
theorem lowBlock2400OK : AllSolved lowBlock2400 := by
  unfold lowBlock2400
  refine addSolved (solveProfile lowW1408 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1408 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1408 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1408 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1409 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1410 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1411 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1412 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2420 : List Profile := [
  [(1,4),(3,1),(31,4),(33,4),(35,1),(61,1),(63,2)],
  [(1,4),(19,1),(21,4),(41,2),(43,4),(61,1),(63,1)],
  [(1,3),(3,1),(29,1),(31,3),(33,4),(61,1),(63,4)],
  [(1,3),(3,1),(29,1),(31,4),(33,3),(61,1),(63,4)],
  [(1,3),(3,1),(29,1),(31,4),(33,4),(61,1),(63,3)],
  [(1,3),(3,1),(29,2),(31,4),(33,2),(61,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,2),(33,4),(61,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,3),(33,3),(61,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,3),(33,4),(61,1),(63,3)],
  [(1,4),(3,1),(29,1),(31,4),(33,2),(61,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,4),(33,3),(61,1),(63,3)],
  [(1,4),(3,1),(29,1),(31,4),(33,4),(61,1),(63,2)],
  [(1,4),(3,1),(29,2),(31,3),(33,2),(61,1),(63,4)],
  [(1,4),(3,1),(29,2),(31,4),(33,1),(61,1),(63,4)],
  [(1,4),(3,1),(29,2),(31,4),(33,2),(61,1),(63,3)],
  [(1,3),(29,1),(31,3),(33,4),(35,1),(61,1),(63,4)],
  [(1,3),(29,1),(31,4),(33,3),(35,1),(61,1),(63,4)],
  [(1,3),(29,1),(31,4),(33,4),(35,1),(61,1),(63,3)],
  [(1,3),(29,1),(31,4),(33,4),(35,1),(61,2),(63,2)],
  [(1,4),(29,1),(31,2),(33,4),(35,1),(61,1),(63,4)]]
theorem lowBlock2420OK : AllSolved lowBlock2420 := by
  unfold lowBlock2420
  refine addSolved (solveProfile lowW1413 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1414 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1415 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1416 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1417 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1418 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1419 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1420 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1417 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1417 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1422 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2440 : List Profile := [
  [(1,4),(29,1),(31,3),(33,3),(35,1),(61,1),(63,4)],
  [(1,4),(29,1),(31,3),(33,4),(35,1),(61,1),(63,3)],
  [(1,4),(29,1),(31,3),(33,4),(35,1),(61,2),(63,2)],
  [(1,4),(29,1),(31,4),(33,2),(35,1),(61,1),(63,4)],
  [(1,4),(29,1),(31,4),(33,3),(35,1),(61,1),(63,3)],
  [(1,4),(29,1),(31,4),(33,3),(35,1),(61,2),(63,2)],
  [(1,4),(29,1),(31,4),(33,4),(35,1),(61,1),(63,2)],
  [(1,4),(29,1),(31,4),(33,4),(35,1),(61,2),(63,1)],
  [(1,3),(3,1),(29,1),(31,3),(33,4),(35,1),(63,4)],
  [(1,3),(3,1),(29,1),(31,4),(33,3),(35,1),(63,4)],
  [(1,3),(3,1),(29,1),(31,4),(33,4),(35,1),(63,3)],
  [(1,4),(3,1),(29,1),(31,2),(33,4),(35,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,3),(33,3),(35,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,3),(33,4),(35,1),(63,3)],
  [(1,4),(3,1),(29,1),(31,4),(33,2),(35,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,4),(33,3),(35,1),(63,3)],
  [(1,4),(3,1),(29,1),(31,4),(33,4),(35,1),(63,2)],
  [(1,3),(3,1),(25,3),(27,2),(49,2),(51,4),(53,2)],
  [(1,3),(3,1),(25,4),(27,1),(49,2),(51,4),(53,2)],
  [(1,3),(3,1),(25,4),(27,2),(49,1),(51,4),(53,2)]]
theorem lowBlock2440OK : AllSolved lowBlock2440 := by
  unfold lowBlock2440
  refine addSolved (solveProfile lowW1423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1423 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1420 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1417 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1425 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1426 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1427 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2460 : List Profile := [
  [(1,3),(3,1),(25,4),(27,2),(49,2),(51,3),(53,2)],
  [(1,3),(3,1),(25,4),(27,2),(49,2),(51,4),(53,1)],
  [(1,4),(3,1),(25,2),(27,2),(49,2),(51,4),(53,2)],
  [(1,4),(3,1),(25,3),(27,1),(49,2),(51,4),(53,2)],
  [(1,4),(3,1),(25,3),(27,2),(49,1),(51,4),(53,2)],
  [(1,4),(3,1),(25,3),(27,2),(49,2),(51,3),(53,2)],
  [(1,4),(3,1),(25,3),(27,2),(49,2),(51,4),(53,1)],
  [(1,4),(3,1),(25,4),(27,1),(49,1),(51,4),(53,2)],
  [(1,4),(3,1),(25,4),(27,1),(49,2),(51,3),(53,2)],
  [(1,4),(3,1),(25,4),(27,1),(49,2),(51,4),(53,1)],
  [(1,4),(3,1),(25,4),(27,2),(49,1),(51,3),(53,2)],
  [(1,4),(3,1),(25,4),(27,2),(49,1),(51,4),(53,1)],
  [(1,4),(3,1),(25,4),(27,2),(49,2),(51,2),(53,2)],
  [(1,4),(3,1),(25,4),(27,2),(49,2),(51,3),(53,1)],
  [(1,4),(3,1),(25,2),(27,4),(29,1),(51,4),(53,1)],
  [(1,4),(3,2),(5,2),(57,1),(59,2),(61,2),(63,4)],
  [(1,4),(3,4),(5,2),(55,1),(57,1),(61,1),(63,4)],
  [(1,4),(3,4),(5,1),(37,1),(39,1),(43,4),(45,2)],
  [(1,4),(3,2),(5,1),(39,1),(41,4),(43,4),(47,1)],
  [(1,4),(5,1),(39,1),(41,4),(43,4),(45,2),(47,1)]]
theorem lowBlock2460OK : AllSolved lowBlock2460 := by
  unfold lowBlock2460
  refine addSolved (solveProfile lowW1427 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1427 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1428 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1429 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1430 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1431 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1432 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1434 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2480 : List Profile := [
  [(1,3),(3,2),(5,1),(41,4),(43,4),(45,2),(47,1)],
  [(1,4),(3,1),(5,1),(41,4),(43,4),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(41,3),(43,4),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(41,4),(43,3),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(41,4),(43,4),(45,1),(47,1)],
  [(1,4),(3,4),(5,1),(39,1),(41,4),(45,2),(47,1)],
  [(1,4),(3,4),(5,2),(39,2),(41,2),(45,2),(47,1)],
  [(1,3),(3,1),(5,1),(39,2),(41,4),(43,4),(45,2)],
  [(1,3),(3,2),(5,1),(39,1),(41,4),(43,4),(45,2)],
  [(1,3),(3,2),(5,1),(39,2),(41,3),(43,4),(45,2)],
  [(1,3),(3,2),(5,1),(39,2),(41,4),(43,3),(45,2)],
  [(1,3),(3,2),(5,1),(39,2),(41,4),(43,4),(45,1)],
  [(1,4),(3,1),(5,1),(39,1),(41,4),(43,4),(45,2)],
  [(1,4),(3,1),(5,1),(39,2),(41,3),(43,4),(45,2)],
  [(1,4),(3,1),(5,1),(39,2),(41,4),(43,3),(45,2)],
  [(1,4),(3,1),(5,1),(39,2),(41,4),(43,4),(45,1)],
  [(1,4),(3,2),(5,1),(39,1),(41,3),(43,4),(45,2)],
  [(1,4),(3,2),(5,1),(39,1),(41,4),(43,3),(45,2)],
  [(1,4),(3,2),(5,1),(39,1),(41,4),(43,4),(45,1)],
  [(1,4),(3,2),(5,1),(39,2),(41,2),(43,4),(45,2)]]
theorem lowBlock2480OK : AllSolved lowBlock2480 := by
  unfold lowBlock2480
  refine addSolved (solveProfile lowW1435 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1436 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1437 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1437 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1437 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1438 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1406 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1406 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2500 : List Profile := [
  [(1,4),(3,2),(5,1),(39,2),(41,3),(43,3),(45,2)],
  [(1,4),(3,2),(5,1),(39,2),(41,3),(43,4),(45,1)],
  [(1,4),(3,2),(5,1),(39,2),(41,4),(43,2),(45,2)],
  [(1,4),(3,2),(5,1),(39,2),(41,4),(43,3),(45,1)],
  [(1,3),(17,1),(19,2),(35,2),(37,4),(53,1),(55,4)],
  [(1,3),(17,1),(19,3),(35,1),(37,4),(53,1),(55,4)],
  [(1,3),(17,1),(19,3),(35,2),(37,3),(53,1),(55,4)],
  [(1,3),(17,1),(19,3),(35,2),(37,4),(53,1),(55,3)],
  [(1,3),(17,1),(19,4),(35,1),(37,3),(53,1),(55,4)],
  [(1,3),(17,1),(19,4),(35,1),(37,4),(53,1),(55,3)],
  [(1,3),(17,1),(19,4),(35,2),(37,2),(53,1),(55,4)],
  [(1,3),(17,1),(19,4),(35,2),(37,3),(53,1),(55,3)],
  [(1,3),(17,1),(19,4),(35,2),(37,4),(53,1),(55,2)],
  [(1,3),(17,2),(19,1),(35,2),(37,4),(53,1),(55,4)],
  [(1,3),(17,2),(19,2),(35,1),(37,4),(53,1),(55,4)],
  [(1,3),(17,2),(19,2),(35,2),(37,3),(53,1),(55,4)],
  [(1,3),(17,2),(19,2),(35,2),(37,4),(53,1),(55,3)],
  [(1,3),(17,2),(19,3),(35,1),(37,3),(53,1),(55,4)],
  [(1,3),(17,2),(19,3),(35,1),(37,4),(53,1),(55,3)],
  [(1,3),(17,2),(19,3),(35,2),(37,2),(53,1),(55,4)]]
theorem lowBlock2500OK : AllSolved lowBlock2500 := by
  unfold lowBlock2500
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1439 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1440 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1439 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1439 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1441 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1441 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1441 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1441 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1441 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1439 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1440 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1439 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1439 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2520 : List Profile := [
  [(1,3),(17,2),(19,3),(35,2),(37,3),(53,1),(55,3)],
  [(1,3),(17,2),(19,3),(35,2),(37,4),(53,1),(55,2)],
  [(1,3),(17,2),(19,4),(35,1),(37,2),(53,1),(55,4)],
  [(1,3),(17,2),(19,4),(35,1),(37,3),(53,1),(55,3)],
  [(1,3),(17,2),(19,4),(35,1),(37,4),(53,1),(55,2)],
  [(1,3),(17,2),(19,4),(35,2),(37,1),(53,1),(55,4)],
  [(1,3),(17,2),(19,4),(35,2),(37,2),(53,1),(55,3)],
  [(1,3),(17,2),(19,4),(35,2),(37,3),(53,1),(55,2)],
  [(1,3),(17,2),(19,4),(35,2),(37,4),(53,1),(55,1)],
  [(1,4),(17,1),(19,1),(35,2),(37,4),(53,1),(55,4)],
  [(1,4),(17,1),(19,2),(35,1),(37,4),(53,1),(55,4)],
  [(1,4),(17,1),(19,2),(35,2),(37,3),(53,1),(55,4)],
  [(1,4),(17,1),(19,2),(35,2),(37,4),(53,1),(55,3)],
  [(1,4),(17,1),(19,3),(35,1),(37,3),(53,1),(55,4)],
  [(1,4),(17,1),(19,3),(35,1),(37,4),(53,1),(55,3)],
  [(1,4),(17,1),(19,3),(35,2),(37,2),(53,1),(55,4)],
  [(1,4),(17,1),(19,3),(35,2),(37,3),(53,1),(55,3)],
  [(1,4),(17,1),(19,3),(35,2),(37,4),(53,1),(55,2)],
  [(1,4),(17,1),(19,4),(35,1),(37,2),(53,1),(55,4)],
  [(1,4),(17,1),(19,4),(35,1),(37,3),(53,1),(55,3)]]
theorem lowBlock2520OK : AllSolved lowBlock2520 := by
  unfold lowBlock2520
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1442 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1443 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2540 : List Profile := [
  [(1,4),(17,1),(19,4),(35,1),(37,4),(53,1),(55,2)],
  [(1,4),(17,1),(19,4),(35,2),(37,1),(53,1),(55,4)],
  [(1,4),(17,1),(19,4),(35,2),(37,2),(53,1),(55,3)],
  [(1,4),(17,1),(19,4),(35,2),(37,3),(53,1),(55,2)],
  [(1,4),(17,1),(19,4),(35,2),(37,4),(53,1),(55,1)],
  [(1,4),(17,2),(19,1),(35,1),(37,4),(53,1),(55,4)],
  [(1,4),(17,2),(19,1),(35,2),(37,3),(53,1),(55,4)],
  [(1,4),(17,2),(19,1),(35,2),(37,4),(53,1),(55,3)],
  [(1,4),(17,2),(19,2),(35,1),(37,3),(53,1),(55,4)],
  [(1,4),(17,2),(19,2),(35,1),(37,4),(53,1),(55,3)],
  [(1,4),(17,2),(19,2),(35,2),(37,2),(53,1),(55,4)],
  [(1,4),(17,2),(19,2),(35,2),(37,3),(53,1),(55,3)],
  [(1,4),(17,2),(19,2),(35,2),(37,4),(53,1),(55,2)],
  [(1,4),(17,2),(19,3),(35,1),(37,2),(53,1),(55,4)],
  [(1,4),(17,2),(19,3),(35,1),(37,3),(53,1),(55,3)],
  [(1,4),(17,2),(19,3),(35,1),(37,4),(53,1),(55,2)],
  [(1,4),(17,2),(19,3),(35,2),(37,1),(53,1),(55,4)],
  [(1,4),(17,2),(19,3),(35,2),(37,2),(53,1),(55,3)],
  [(1,4),(17,2),(19,3),(35,2),(37,3),(53,1),(55,2)],
  [(1,4),(17,2),(19,3),(35,2),(37,4),(53,1),(55,1)]]
theorem lowBlock2540OK : AllSolved lowBlock2540 := by
  unfold lowBlock2540
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1444 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1446 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1446 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2560 : List Profile := [
  [(1,4),(17,2),(19,4),(35,1),(37,1),(53,1),(55,4)],
  [(1,4),(17,2),(19,4),(35,1),(37,2),(53,1),(55,3)],
  [(1,4),(17,2),(19,4),(35,1),(37,3),(53,1),(55,2)],
  [(1,4),(17,2),(19,4),(35,1),(37,4),(53,1),(55,1)],
  [(1,4),(17,2),(19,4),(35,2),(37,1),(53,1),(55,3)],
  [(1,4),(17,2),(19,4),(35,2),(37,2),(53,1),(55,2)],
  [(1,4),(17,2),(19,4),(35,2),(37,3),(53,1),(55,1)],
  [(1,4),(17,1),(19,4),(37,2),(39,1),(55,4),(57,1)],
  [(1,4),(3,1),(23,1),(25,4),(49,1),(51,4),(53,2)],
  [(1,3),(23,1),(25,1),(27,4),(49,2),(51,4),(53,2)],
  [(1,3),(23,1),(25,2),(27,3),(49,2),(51,4),(53,2)],
  [(1,3),(23,1),(25,2),(27,4),(49,1),(51,4),(53,2)],
  [(1,3),(23,1),(25,2),(27,4),(49,2),(51,3),(53,2)],
  [(1,3),(23,1),(25,2),(27,4),(49,2),(51,4),(53,1)],
  [(1,3),(23,1),(25,3),(27,2),(49,2),(51,4),(53,2)],
  [(1,3),(23,1),(25,3),(27,3),(49,1),(51,4),(53,2)],
  [(1,3),(23,1),(25,3),(27,3),(49,2),(51,3),(53,2)],
  [(1,3),(23,1),(25,3),(27,3),(49,2),(51,4),(53,1)],
  [(1,3),(23,1),(25,3),(27,4),(49,1),(51,3),(53,2)],
  [(1,3),(23,1),(25,3),(27,4),(49,1),(51,4),(53,1)]]
theorem lowBlock2560OK : AllSolved lowBlock2560 := by
  unfold lowBlock2560
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1447 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1447 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1445 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1447 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1448 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1450 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1450 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1450 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1450 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2580 : List Profile := [
  [(1,3),(23,1),(25,3),(27,4),(49,2),(51,2),(53,2)],
  [(1,3),(23,1),(25,3),(27,4),(49,2),(51,3),(53,1)],
  [(1,3),(23,1),(25,4),(27,1),(49,2),(51,4),(53,2)],
  [(1,3),(23,1),(25,4),(27,2),(49,1),(51,4),(53,2)],
  [(1,3),(23,1),(25,4),(27,2),(49,2),(51,3),(53,2)],
  [(1,3),(23,1),(25,4),(27,2),(49,2),(51,4),(53,1)],
  [(1,3),(23,1),(25,4),(27,3),(49,1),(51,3),(53,2)],
  [(1,3),(23,1),(25,4),(27,3),(49,1),(51,4),(53,1)],
  [(1,3),(23,1),(25,4),(27,3),(49,2),(51,2),(53,2)],
  [(1,3),(23,1),(25,4),(27,3),(49,2),(51,3),(53,1)],
  [(1,3),(23,1),(25,4),(27,4),(49,1),(51,2),(53,2)],
  [(1,3),(23,1),(25,4),(27,4),(49,1),(51,3),(53,1)],
  [(1,3),(23,1),(25,4),(27,4),(49,2),(51,1),(53,2)],
  [(1,3),(23,1),(25,4),(27,4),(49,2),(51,2),(53,1)],
  [(1,4),(23,1),(25,1),(27,3),(49,2),(51,4),(53,2)],
  [(1,4),(23,1),(25,1),(27,4),(49,1),(51,4),(53,2)],
  [(1,4),(23,1),(25,1),(27,4),(49,2),(51,3),(53,2)],
  [(1,4),(23,1),(25,1),(27,4),(49,2),(51,4),(53,1)],
  [(1,4),(23,1),(25,2),(27,2),(49,2),(51,4),(53,2)],
  [(1,4),(23,1),(25,2),(27,3),(49,1),(51,4),(53,2)]]
theorem lowBlock2580OK : AllSolved lowBlock2580 := by
  unfold lowBlock2580
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1453 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1453 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1453 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1453 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1454 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1455 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1455 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1455 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1456 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1457 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2600 : List Profile := [
  [(1,4),(23,1),(25,2),(27,3),(49,2),(51,3),(53,2)],
  [(1,4),(23,1),(25,2),(27,3),(49,2),(51,4),(53,1)],
  [(1,4),(23,1),(25,2),(27,4),(49,1),(51,3),(53,2)],
  [(1,4),(23,1),(25,2),(27,4),(49,1),(51,4),(53,1)],
  [(1,4),(23,1),(25,2),(27,4),(49,2),(51,2),(53,2)],
  [(1,4),(23,1),(25,2),(27,4),(49,2),(51,3),(53,1)],
  [(1,4),(23,1),(25,3),(27,1),(49,2),(51,4),(53,2)],
  [(1,4),(23,1),(25,3),(27,2),(49,1),(51,4),(53,2)],
  [(1,4),(23,1),(25,3),(27,2),(49,2),(51,3),(53,2)],
  [(1,4),(23,1),(25,3),(27,2),(49,2),(51,4),(53,1)],
  [(1,4),(23,1),(25,3),(27,3),(49,1),(51,3),(53,2)],
  [(1,4),(23,1),(25,3),(27,3),(49,1),(51,4),(53,1)],
  [(1,4),(23,1),(25,3),(27,3),(49,2),(51,2),(53,2)],
  [(1,4),(23,1),(25,3),(27,3),(49,2),(51,3),(53,1)],
  [(1,4),(23,1),(25,3),(27,4),(49,1),(51,2),(53,2)],
  [(1,4),(23,1),(25,3),(27,4),(49,1),(51,3),(53,1)],
  [(1,4),(23,1),(25,3),(27,4),(49,2),(51,1),(53,2)],
  [(1,4),(23,1),(25,3),(27,4),(49,2),(51,2),(53,1)],
  [(1,4),(23,1),(25,4),(27,1),(49,1),(51,4),(53,2)],
  [(1,4),(23,1),(25,4),(27,1),(49,2),(51,3),(53,2)]]
theorem lowBlock2600OK : AllSolved lowBlock2600 := by
  unfold lowBlock2600
  refine addSolved (solveProfile lowW1457 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1457 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1457 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1457 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1457 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1457 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1456 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1456 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1456 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2620 : List Profile := [
  [(1,4),(23,1),(25,4),(27,1),(49,2),(51,4),(53,1)],
  [(1,4),(23,1),(25,4),(27,2),(49,1),(51,3),(53,2)],
  [(1,4),(23,1),(25,4),(27,2),(49,1),(51,4),(53,1)],
  [(1,4),(23,1),(25,4),(27,2),(49,2),(51,2),(53,2)],
  [(1,4),(23,1),(25,4),(27,2),(49,2),(51,3),(53,1)],
  [(1,4),(23,1),(25,4),(27,3),(49,1),(51,2),(53,2)],
  [(1,4),(23,1),(25,4),(27,3),(49,1),(51,3),(53,1)],
  [(1,4),(23,1),(25,4),(27,3),(49,2),(51,1),(53,2)],
  [(1,4),(23,1),(25,4),(27,3),(49,2),(51,2),(53,1)],
  [(1,4),(23,1),(25,4),(27,4),(49,1),(51,1),(53,2)],
  [(1,4),(23,1),(25,4),(27,4),(49,1),(51,2),(53,1)],
  [(1,4),(23,1),(25,4),(27,4),(49,2),(51,1),(53,1)],
  [(1,3),(3,1),(23,1),(25,4),(27,2),(51,4),(53,2)],
  [(1,4),(3,1),(23,1),(25,3),(27,2),(51,4),(53,2)],
  [(1,4),(3,1),(23,1),(25,4),(27,1),(51,4),(53,2)],
  [(1,4),(3,1),(23,1),(25,4),(27,2),(51,3),(53,2)],
  [(1,4),(3,1),(23,1),(25,4),(27,2),(51,4),(53,1)],
  [(1,4),(3,1),(23,1),(25,4),(27,2),(49,1),(53,4)],
  [(1,4),(3,1),(23,1),(25,4),(27,2),(49,1),(51,4)],
  [(1,4),(13,1),(15,2),(41,1),(43,4),(55,1),(57,4)]]
theorem lowBlock2620OK : AllSolved lowBlock2620 := by
  unfold lowBlock2620
  refine addSolved (solveProfile lowW1456 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1458 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1459 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1459 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1459 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1459 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1460 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2640 : List Profile := [
  [(1,4),(13,1),(15,2),(27,1),(29,4),(41,1),(43,4)],
  [(1,4),(13,2),(15,2),(27,1),(29,2),(41,2),(43,4)],
  [(1,4),(3,4),(5,4),(9,2),(11,1),(13,1),(15,1)],
  [(1,4),(3,1),(7,1),(9,1),(59,2),(61,4),(63,4)],
  [(1,4),(3,2),(5,2),(7,1),(59,2),(61,2),(63,4)],
  [(1,3),(3,1),(5,4),(7,4),(9,2),(11,2),(13,1)],
  [(1,3),(3,2),(5,3),(7,4),(9,2),(11,2),(13,1)],
  [(1,3),(3,2),(5,4),(7,3),(9,2),(11,2),(13,1)],
  [(1,3),(3,2),(5,4),(7,4),(9,1),(11,2),(13,1)],
  [(1,3),(3,2),(5,4),(7,4),(9,2),(11,1),(13,1)],
  [(1,3),(3,3),(5,2),(7,4),(9,2),(11,2),(13,1)],
  [(1,3),(3,3),(5,3),(7,3),(9,2),(11,2),(13,1)],
  [(1,3),(3,3),(5,3),(7,4),(9,1),(11,2),(13,1)],
  [(1,3),(3,3),(5,3),(7,4),(9,2),(11,1),(13,1)],
  [(1,3),(3,3),(5,4),(7,2),(9,2),(11,2),(13,1)],
  [(1,3),(3,3),(5,4),(7,3),(9,1),(11,2),(13,1)],
  [(1,3),(3,3),(5,4),(7,3),(9,2),(11,1),(13,1)],
  [(1,3),(3,3),(5,4),(7,4),(9,1),(11,1),(13,1)],
  [(1,3),(3,4),(5,1),(7,4),(9,2),(11,2),(13,1)],
  [(1,3),(3,4),(5,2),(7,3),(9,2),(11,2),(13,1)]]
theorem lowBlock2640OK : AllSolved lowBlock2640 := by
  unfold lowBlock2640
  refine addSolved (solveProfile lowW1460 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1461 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1462 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1463 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1464 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1465 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1466 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1467 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1467 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1468 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1469 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1470 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1470 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1471 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1473 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2660 : List Profile := [
  [(1,3),(3,4),(5,2),(7,4),(9,1),(11,2),(13,1)],
  [(1,3),(3,4),(5,2),(7,4),(9,2),(11,1),(13,1)],
  [(1,3),(3,4),(5,3),(7,2),(9,2),(11,2),(13,1)],
  [(1,3),(3,4),(5,3),(7,3),(9,1),(11,2),(13,1)],
  [(1,3),(3,4),(5,3),(7,3),(9,2),(11,1),(13,1)],
  [(1,3),(3,4),(5,3),(7,4),(9,1),(11,1),(13,1)],
  [(1,3),(3,4),(5,4),(7,1),(9,2),(11,2),(13,1)],
  [(1,3),(3,4),(5,4),(7,2),(9,1),(11,2),(13,1)],
  [(1,3),(3,4),(5,4),(7,2),(9,2),(11,1),(13,1)],
  [(1,3),(3,4),(5,4),(7,3),(9,1),(11,1),(13,1)],
  [(1,4),(3,1),(5,3),(7,4),(9,2),(11,2),(13,1)],
  [(1,4),(3,1),(5,4),(7,3),(9,2),(11,2),(13,1)],
  [(1,4),(3,1),(5,4),(7,4),(9,1),(11,2),(13,1)],
  [(1,4),(3,1),(5,4),(7,4),(9,2),(11,1),(13,1)],
  [(1,4),(3,2),(5,2),(7,4),(9,2),(11,2),(13,1)],
  [(1,4),(3,2),(5,3),(7,3),(9,2),(11,2),(13,1)],
  [(1,4),(3,2),(5,3),(7,4),(9,1),(11,2),(13,1)],
  [(1,4),(3,2),(5,3),(7,4),(9,2),(11,1),(13,1)],
  [(1,4),(3,2),(5,4),(7,2),(9,2),(11,2),(13,1)],
  [(1,4),(3,2),(5,4),(7,3),(9,1),(11,2),(13,1)]]
theorem lowBlock2660OK : AllSolved lowBlock2660 := by
  unfold lowBlock2660
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1475 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1475 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1475 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1476 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1476 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1476 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1477 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2680 : List Profile := [
  [(1,4),(3,2),(5,4),(7,3),(9,2),(11,1),(13,1)],
  [(1,4),(3,2),(5,4),(7,4),(9,1),(11,1),(13,1)],
  [(1,4),(3,3),(5,1),(7,4),(9,2),(11,2),(13,1)],
  [(1,4),(3,3),(5,2),(7,3),(9,2),(11,2),(13,1)],
  [(1,4),(3,3),(5,2),(7,4),(9,1),(11,2),(13,1)],
  [(1,4),(3,3),(5,2),(7,4),(9,2),(11,1),(13,1)],
  [(1,4),(3,3),(5,3),(7,2),(9,2),(11,2),(13,1)],
  [(1,4),(3,3),(5,3),(7,3),(9,1),(11,2),(13,1)],
  [(1,4),(3,3),(5,3),(7,3),(9,2),(11,1),(13,1)],
  [(1,4),(3,3),(5,3),(7,4),(9,1),(11,1),(13,1)],
  [(1,4),(3,3),(5,4),(7,1),(9,2),(11,2),(13,1)],
  [(1,4),(3,3),(5,4),(7,2),(9,1),(11,2),(13,1)],
  [(1,4),(3,3),(5,4),(7,2),(9,2),(11,1),(13,1)],
  [(1,4),(3,3),(5,4),(7,3),(9,1),(11,1),(13,1)],
  [(1,4),(3,4),(5,1),(7,3),(9,2),(11,2),(13,1)],
  [(1,4),(3,4),(5,1),(7,4),(9,1),(11,2),(13,1)],
  [(1,4),(3,4),(5,1),(7,4),(9,2),(11,1),(13,1)],
  [(1,4),(3,4),(5,2),(7,2),(9,2),(11,2),(13,1)],
  [(1,4),(3,4),(5,2),(7,3),(9,1),(11,2),(13,1)],
  [(1,4),(3,4),(5,2),(7,3),(9,2),(11,1),(13,1)]]
theorem lowBlock2680OK : AllSolved lowBlock2680 := by
  unfold lowBlock2680
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2700 : List Profile := [
  [(1,4),(3,4),(5,2),(7,4),(9,1),(11,1),(13,1)],
  [(1,4),(3,4),(5,3),(7,1),(9,2),(11,2),(13,1)],
  [(1,4),(3,4),(5,3),(7,2),(9,1),(11,2),(13,1)],
  [(1,4),(3,4),(5,3),(7,2),(9,2),(11,1),(13,1)],
  [(1,4),(3,4),(5,3),(7,3),(9,1),(11,1),(13,1)],
  [(1,4),(3,4),(5,4),(7,1),(9,1),(11,2),(13,1)],
  [(1,4),(3,4),(5,4),(7,1),(9,2),(11,1),(13,1)],
  [(1,4),(3,4),(5,4),(7,2),(9,1),(11,1),(13,1)],
  [(1,4),(3,4),(5,4),(7,2),(11,1),(13,1),(15,1)],
  [(1,3),(3,4),(5,4),(7,2),(9,2),(13,1),(15,1)],
  [(1,4),(3,3),(5,4),(7,2),(9,2),(13,1),(15,1)],
  [(1,4),(3,4),(5,3),(7,2),(9,2),(13,1),(15,1)],
  [(1,4),(3,4),(5,4),(7,1),(9,2),(13,1),(15,1)],
  [(1,4),(3,4),(5,4),(7,2),(9,1),(13,1),(15,1)],
  [(1,3),(3,3),(5,4),(7,2),(9,2),(11,2),(15,1)],
  [(1,3),(3,4),(5,3),(7,2),(9,2),(11,2),(15,1)],
  [(1,3),(3,4),(5,4),(7,1),(9,2),(11,2),(15,1)],
  [(1,3),(3,4),(5,4),(7,2),(9,1),(11,2),(15,1)],
  [(1,3),(3,4),(5,4),(7,2),(9,2),(11,1),(15,1)],
  [(1,4),(3,2),(5,4),(7,2),(9,2),(11,2),(15,1)]]
theorem lowBlock2700OK : AllSolved lowBlock2700 := by
  unfold lowBlock2700
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1462 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1475 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1480 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1480 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1462 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1480 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2720 : List Profile := [
  [(1,4),(3,3),(5,3),(7,2),(9,2),(11,2),(15,1)],
  [(1,4),(3,3),(5,4),(7,1),(9,2),(11,2),(15,1)],
  [(1,4),(3,3),(5,4),(7,2),(9,1),(11,2),(15,1)],
  [(1,4),(3,3),(5,4),(7,2),(9,2),(11,1),(15,1)],
  [(1,4),(3,4),(5,2),(7,2),(9,2),(11,2),(15,1)],
  [(1,4),(3,4),(5,3),(7,1),(9,2),(11,2),(15,1)],
  [(1,4),(3,4),(5,3),(7,2),(9,1),(11,2),(15,1)],
  [(1,4),(3,4),(5,3),(7,2),(9,2),(11,1),(15,1)],
  [(1,4),(3,4),(5,4),(7,1),(9,1),(11,2),(15,1)],
  [(1,4),(3,4),(5,4),(7,1),(9,2),(11,1),(15,1)],
  [(1,4),(3,4),(5,4),(7,2),(9,1),(11,1),(15,1)],
  [(1,4),(3,4),(7,2),(9,4),(11,1),(15,1),(17,1)],
  [(1,4),(3,2),(5,4),(7,4),(9,1),(15,1),(17,1)],
  [(1,3),(3,1),(29,1),(31,2),(33,4),(35,1),(61,1),(63,4)],
  [(1,3),(3,1),(29,1),(31,3),(33,3),(35,1),(61,1),(63,4)],
  [(1,3),(3,1),(29,1),(31,3),(33,4),(35,1),(61,1),(63,3)],
  [(1,3),(3,1),(29,1),(31,4),(33,2),(35,1),(61,1),(63,4)],
  [(1,3),(3,1),(29,1),(31,4),(33,3),(35,1),(61,1),(63,3)],
  [(1,3),(3,1),(29,1),(31,4),(33,4),(35,1),(61,1),(63,2)],
  [(1,4),(3,1),(29,1),(31,1),(33,4),(35,1),(61,1),(63,4)]]
theorem lowBlock2720OK : AllSolved lowBlock2720 := by
  unfold lowBlock2720
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1462 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1481 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1482 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1420 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1415 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1420 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1421 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1417 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2740 : List Profile := [
  [(1,4),(3,1),(29,1),(31,2),(33,3),(35,1),(61,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,2),(33,4),(35,1),(61,1),(63,3)],
  [(1,4),(3,1),(29,1),(31,3),(33,2),(35,1),(61,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,3),(33,3),(35,1),(61,1),(63,3)],
  [(1,4),(3,1),(29,1),(31,3),(33,4),(35,1),(61,1),(63,2)],
  [(1,4),(3,1),(29,1),(31,4),(33,1),(35,1),(61,1),(63,4)],
  [(1,4),(3,1),(29,1),(31,4),(33,2),(35,1),(61,1),(63,3)],
  [(1,4),(3,1),(29,1),(31,4),(33,3),(35,1),(61,1),(63,2)],
  [(1,4),(3,1),(29,1),(31,4),(33,4),(35,1),(61,1),(63,1)],
  [(1,3),(3,1),(5,1),(39,1),(41,4),(43,4),(45,2),(47,1)],
  [(1,3),(3,2),(5,1),(39,1),(41,3),(43,4),(45,2),(47,1)],
  [(1,3),(3,2),(5,1),(39,1),(41,4),(43,3),(45,2),(47,1)],
  [(1,3),(3,2),(5,1),(39,1),(41,4),(43,4),(45,1),(47,1)],
  [(1,3),(3,2),(5,1),(39,2),(41,2),(43,4),(45,2),(47,1)],
  [(1,4),(3,1),(5,1),(39,1),(41,3),(43,4),(45,2),(47,1)],
  [(1,4),(3,1),(5,1),(39,1),(41,4),(43,3),(45,2),(47,1)],
  [(1,4),(3,1),(5,1),(39,1),(41,4),(43,4),(45,1),(47,1)],
  [(1,4),(3,1),(5,1),(39,2),(41,2),(43,4),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(39,1),(41,2),(43,4),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(39,1),(41,3),(43,3),(45,2),(47,1)]]
theorem lowBlock2740OK : AllSolved lowBlock2740 := by
  unfold lowBlock2740
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1424 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1483 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1403 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1484 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1404 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1405 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1406 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2760 : List Profile := [
  [(1,4),(3,2),(5,1),(39,1),(41,3),(43,4),(45,1),(47,1)],
  [(1,4),(3,2),(5,1),(39,1),(41,4),(43,2),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(39,1),(41,4),(43,3),(45,1),(47,1)],
  [(1,4),(3,2),(5,1),(39,2),(41,1),(43,4),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(39,2),(41,2),(43,3),(45,2),(47,1)],
  [(1,4),(3,2),(5,1),(39,2),(41,2),(43,4),(45,1),(47,1)],
  [(1,4),(3,2),(5,2),(39,2),(41,2),(43,2),(45,2),(47,1)],
  [(1,3),(3,1),(23,1),(25,3),(27,2),(49,1),(51,4),(53,2)],
  [(1,3),(3,1),(23,1),(25,4),(27,1),(49,1),(51,4),(53,2)],
  [(1,3),(3,1),(23,1),(25,4),(27,2),(49,1),(51,3),(53,2)],
  [(1,3),(3,1),(23,1),(25,4),(27,2),(49,1),(51,4),(53,1)],
  [(1,4),(3,1),(23,1),(25,2),(27,2),(49,1),(51,4),(53,2)],
  [(1,4),(3,1),(23,1),(25,3),(27,1),(49,1),(51,4),(53,2)],
  [(1,4),(3,1),(23,1),(25,3),(27,2),(49,1),(51,3),(53,2)],
  [(1,4),(3,1),(23,1),(25,3),(27,2),(49,1),(51,4),(53,1)],
  [(1,4),(3,1),(23,1),(25,4),(27,1),(49,1),(51,3),(53,2)],
  [(1,4),(3,1),(23,1),(25,4),(27,1),(49,1),(51,4),(53,1)],
  [(1,4),(3,1),(23,1),(25,4),(27,2),(49,1),(51,2),(53,2)],
  [(1,4),(3,1),(23,1),(25,4),(27,2),(49,1),(51,3),(53,1)],
  [(1,3),(3,2),(5,2),(7,1),(57,1),(59,2),(61,2),(63,4)]]
theorem lowBlock2760OK : AllSolved lowBlock2760 := by
  unfold lowBlock2760
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1433 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1451 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1452 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1449 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1485 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2780 : List Profile := [
  [(1,4),(3,1),(5,2),(7,1),(57,1),(59,2),(61,2),(63,4)],
  [(1,4),(3,2),(5,1),(7,1),(57,1),(59,2),(61,2),(63,4)],
  [(1,4),(3,2),(5,2),(7,1),(57,1),(59,1),(61,2),(63,4)],
  [(1,4),(3,2),(5,2),(7,1),(57,1),(59,2),(61,1),(63,4)],
  [(1,4),(3,2),(5,2),(7,1),(57,1),(59,2),(61,2),(63,3)],
  [(1,3),(3,3),(5,4),(7,2),(9,2),(11,1),(13,1),(15,1)],
  [(1,3),(3,4),(5,2),(7,2),(9,2),(11,2),(13,1),(15,1)],
  [(1,3),(3,4),(5,3),(7,2),(9,2),(11,1),(13,1),(15,1)],
  [(1,3),(3,4),(5,4),(7,1),(9,2),(11,1),(13,1),(15,1)],
  [(1,3),(3,4),(5,4),(7,2),(9,1),(11,1),(13,1),(15,1)],
  [(1,4),(3,2),(5,4),(7,2),(9,2),(11,1),(13,1),(15,1)],
  [(1,4),(3,3),(5,2),(7,2),(9,2),(11,2),(13,1),(15,1)],
  [(1,4),(3,3),(5,3),(7,2),(9,2),(11,1),(13,1),(15,1)],
  [(1,4),(3,3),(5,4),(7,1),(9,2),(11,1),(13,1),(15,1)],
  [(1,4),(3,3),(5,4),(7,2),(9,1),(11,1),(13,1),(15,1)],
  [(1,4),(3,4),(5,1),(7,2),(9,2),(11,2),(13,1),(15,1)],
  [(1,4),(3,4),(5,2),(7,1),(9,2),(11,2),(13,1),(15,1)],
  [(1,4),(3,4),(5,2),(7,2),(9,1),(11,2),(13,1),(15,1)],
  [(1,4),(3,4),(5,2),(7,2),(9,2),(11,1),(13,1),(15,1)],
  [(1,4),(3,4),(5,3),(7,1),(9,2),(11,1),(13,1),(15,1)]]
theorem lowBlock2780OK : AllSolved lowBlock2780 := by
  unfold lowBlock2780
  refine addSolved (solveProfile lowW1486 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1430 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1430 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1430 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1430 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1474 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1475 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1472 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1478 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowBlock2800 : List Profile := [
  [(1,4),(3,4),(5,3),(7,2),(9,1),(11,1),(13,1),(15,1)],
  [(1,4),(3,4),(5,4),(7,1),(9,1),(11,1),(13,1),(15,1)]]
theorem lowBlock2800OK : AllSolved lowBlock2800 := by
  unfold lowBlock2800
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  refine addSolved (solveProfile lowW1479 _ ?_) ?_
  · decide +kernel
  exact nilSolved
def lowTable : List Profile := (((((((lowBlock0 ++ lowBlock20) ++ (lowBlock40 ++ lowBlock60)) ++ ((lowBlock80 ++ lowBlock100) ++ (lowBlock120 ++ lowBlock140))) ++ (((lowBlock160 ++ lowBlock180) ++ (lowBlock200 ++ lowBlock220)) ++ ((lowBlock240 ++ lowBlock260) ++ (lowBlock280 ++ (lowBlock300 ++ lowBlock320))))) ++ ((((lowBlock340 ++ lowBlock360) ++ (lowBlock380 ++ lowBlock400)) ++ ((lowBlock420 ++ lowBlock440) ++ (lowBlock460 ++ (lowBlock480 ++ lowBlock500)))) ++ (((lowBlock520 ++ lowBlock540) ++ (lowBlock560 ++ lowBlock580)) ++ ((lowBlock600 ++ lowBlock620) ++ (lowBlock640 ++ (lowBlock660 ++ lowBlock680)))))) ++ (((((lowBlock700 ++ lowBlock720) ++ (lowBlock740 ++ lowBlock760)) ++ ((lowBlock780 ++ lowBlock800) ++ (lowBlock820 ++ lowBlock840))) ++ (((lowBlock860 ++ lowBlock880) ++ (lowBlock900 ++ lowBlock920)) ++ ((lowBlock940 ++ lowBlock960) ++ (lowBlock980 ++ (lowBlock1000 ++ lowBlock1020))))) ++ ((((lowBlock1040 ++ lowBlock1060) ++ (lowBlock1080 ++ lowBlock1100)) ++ ((lowBlock1120 ++ lowBlock1140) ++ (lowBlock1160 ++ (lowBlock1180 ++ lowBlock1200)))) ++ (((lowBlock1220 ++ lowBlock1240) ++ (lowBlock1260 ++ lowBlock1280)) ++ ((lowBlock1300 ++ lowBlock1320) ++ (lowBlock1340 ++ (lowBlock1360 ++ lowBlock1380))))))) ++ ((((((lowBlock1400 ++ lowBlock1420) ++ (lowBlock1440 ++ lowBlock1460)) ++ ((lowBlock1480 ++ lowBlock1500) ++ (lowBlock1520 ++ lowBlock1540))) ++ (((lowBlock1560 ++ lowBlock1580) ++ (lowBlock1600 ++ lowBlock1620)) ++ ((lowBlock1640 ++ lowBlock1660) ++ (lowBlock1680 ++ (lowBlock1700 ++ lowBlock1720))))) ++ ((((lowBlock1740 ++ lowBlock1760) ++ (lowBlock1780 ++ lowBlock1800)) ++ ((lowBlock1820 ++ lowBlock1840) ++ (lowBlock1860 ++ (lowBlock1880 ++ lowBlock1900)))) ++ (((lowBlock1920 ++ lowBlock1940) ++ (lowBlock1960 ++ lowBlock1980)) ++ ((lowBlock2000 ++ lowBlock2020) ++ (lowBlock2040 ++ (lowBlock2060 ++ lowBlock2080)))))) ++ (((((lowBlock2100 ++ lowBlock2120) ++ (lowBlock2140 ++ lowBlock2160)) ++ ((lowBlock2180 ++ lowBlock2200) ++ (lowBlock2220 ++ (lowBlock2240 ++ lowBlock2260)))) ++ (((lowBlock2280 ++ lowBlock2300) ++ (lowBlock2320 ++ lowBlock2340)) ++ ((lowBlock2360 ++ lowBlock2380) ++ (lowBlock2400 ++ (lowBlock2420 ++ lowBlock2440))))) ++ ((((lowBlock2460 ++ lowBlock2480) ++ (lowBlock2500 ++ lowBlock2520)) ++ ((lowBlock2540 ++ lowBlock2560) ++ (lowBlock2580 ++ (lowBlock2600 ++ lowBlock2620)))) ++ (((lowBlock2640 ++ lowBlock2660) ++ (lowBlock2680 ++ lowBlock2700)) ++ ((lowBlock2720 ++ lowBlock2740) ++ (lowBlock2760 ++ (lowBlock2780 ++ lowBlock2800))))))))
theorem lowSolved : AllSolved lowTable :=
  (joinSolved (joinSolved (joinSolved (joinSolved (joinSolved (joinSolved (joinSolved lowBlock0OK lowBlock20OK) (joinSolved lowBlock40OK lowBlock60OK)) (joinSolved (joinSolved lowBlock80OK lowBlock100OK) (joinSolved lowBlock120OK lowBlock140OK))) (joinSolved (joinSolved (joinSolved lowBlock160OK lowBlock180OK) (joinSolved lowBlock200OK lowBlock220OK)) (joinSolved (joinSolved lowBlock240OK lowBlock260OK) (joinSolved lowBlock280OK (joinSolved lowBlock300OK lowBlock320OK))))) (joinSolved (joinSolved (joinSolved (joinSolved lowBlock340OK lowBlock360OK) (joinSolved lowBlock380OK lowBlock400OK)) (joinSolved (joinSolved lowBlock420OK lowBlock440OK) (joinSolved lowBlock460OK (joinSolved lowBlock480OK lowBlock500OK)))) (joinSolved (joinSolved (joinSolved lowBlock520OK lowBlock540OK) (joinSolved lowBlock560OK lowBlock580OK)) (joinSolved (joinSolved lowBlock600OK lowBlock620OK) (joinSolved lowBlock640OK (joinSolved lowBlock660OK lowBlock680OK)))))) (joinSolved (joinSolved (joinSolved (joinSolved (joinSolved lowBlock700OK lowBlock720OK) (joinSolved lowBlock740OK lowBlock760OK)) (joinSolved (joinSolved lowBlock780OK lowBlock800OK) (joinSolved lowBlock820OK lowBlock840OK))) (joinSolved (joinSolved (joinSolved lowBlock860OK lowBlock880OK) (joinSolved lowBlock900OK lowBlock920OK)) (joinSolved (joinSolved lowBlock940OK lowBlock960OK) (joinSolved lowBlock980OK (joinSolved lowBlock1000OK lowBlock1020OK))))) (joinSolved (joinSolved (joinSolved (joinSolved lowBlock1040OK lowBlock1060OK) (joinSolved lowBlock1080OK lowBlock1100OK)) (joinSolved (joinSolved lowBlock1120OK lowBlock1140OK) (joinSolved lowBlock1160OK (joinSolved lowBlock1180OK lowBlock1200OK)))) (joinSolved (joinSolved (joinSolved lowBlock1220OK lowBlock1240OK) (joinSolved lowBlock1260OK lowBlock1280OK)) (joinSolved (joinSolved lowBlock1300OK lowBlock1320OK) (joinSolved lowBlock1340OK (joinSolved lowBlock1360OK lowBlock1380OK))))))) (joinSolved (joinSolved (joinSolved (joinSolved (joinSolved (joinSolved lowBlock1400OK lowBlock1420OK) (joinSolved lowBlock1440OK lowBlock1460OK)) (joinSolved (joinSolved lowBlock1480OK lowBlock1500OK) (joinSolved lowBlock1520OK lowBlock1540OK))) (joinSolved (joinSolved (joinSolved lowBlock1560OK lowBlock1580OK) (joinSolved lowBlock1600OK lowBlock1620OK)) (joinSolved (joinSolved lowBlock1640OK lowBlock1660OK) (joinSolved lowBlock1680OK (joinSolved lowBlock1700OK lowBlock1720OK))))) (joinSolved (joinSolved (joinSolved (joinSolved lowBlock1740OK lowBlock1760OK) (joinSolved lowBlock1780OK lowBlock1800OK)) (joinSolved (joinSolved lowBlock1820OK lowBlock1840OK) (joinSolved lowBlock1860OK (joinSolved lowBlock1880OK lowBlock1900OK)))) (joinSolved (joinSolved (joinSolved lowBlock1920OK lowBlock1940OK) (joinSolved lowBlock1960OK lowBlock1980OK)) (joinSolved (joinSolved lowBlock2000OK lowBlock2020OK) (joinSolved lowBlock2040OK (joinSolved lowBlock2060OK lowBlock2080OK)))))) (joinSolved (joinSolved (joinSolved (joinSolved (joinSolved lowBlock2100OK lowBlock2120OK) (joinSolved lowBlock2140OK lowBlock2160OK)) (joinSolved (joinSolved lowBlock2180OK lowBlock2200OK) (joinSolved lowBlock2220OK (joinSolved lowBlock2240OK lowBlock2260OK)))) (joinSolved (joinSolved (joinSolved lowBlock2280OK lowBlock2300OK) (joinSolved lowBlock2320OK lowBlock2340OK)) (joinSolved (joinSolved lowBlock2360OK lowBlock2380OK) (joinSolved lowBlock2400OK (joinSolved lowBlock2420OK lowBlock2440OK))))) (joinSolved (joinSolved (joinSolved (joinSolved lowBlock2460OK lowBlock2480OK) (joinSolved lowBlock2500OK lowBlock2520OK)) (joinSolved (joinSolved lowBlock2540OK lowBlock2560OK) (joinSolved lowBlock2580OK (joinSolved lowBlock2600OK lowBlock2620OK)))) (joinSolved (joinSolved (joinSolved lowBlock2640OK lowBlock2660OK) (joinSolved lowBlock2680OK lowBlock2700OK)) (joinSolved (joinSolved lowBlock2720OK lowBlock2740OK) (joinSolved lowBlock2760OK (joinSolved lowBlock2780OK lowBlock2800OK))))))))
theorem lowTable_size : lowTable.length = 2802 := by decide +kernel
theorem lowCases (A : Finset ℕ) (u : ℤ) (p : Profile) (hp : p ∈ lowTable)
    (h : Present A u p) : Goal A := lowSolved p hp A u h
#print axioms lowCases
end H17Proof
