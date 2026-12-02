import Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace ZF191Startup191
structure Row where
  write : Bool
  right : Bool
  next : Nat
  deriving Repr, DecidableEq, Inhabited
/-- Literal table from zf191/zf191.tm, SHA-256 dda915a0231d1f13cadf1095c860c9f0064193c46cc787d7d42cab2bfef9360a. -/
def machineRows : Array (Row × Row) := #[
  (⟨⟨True, false, 1⟩, ⟨True, true, 191⟩⟩),
  (⟨⟨False, false, 2⟩, ⟨True, false, 3⟩⟩),
  (⟨⟨False, false, 3⟩, ⟨True, false, 4⟩⟩),
  (⟨⟨False, false, 5⟩, ⟨True, false, 6⟩⟩),
  (⟨⟨False, false, 7⟩, ⟨True, false, 8⟩⟩),
  (⟨⟨False, false, 9⟩, ⟨True, false, 10⟩⟩),
  (⟨⟨False, false, 11⟩, ⟨True, false, 12⟩⟩),
  (⟨⟨False, false, 13⟩, ⟨True, false, 14⟩⟩),
  (⟨⟨False, false, 15⟩, ⟨True, false, 16⟩⟩),
  (⟨⟨False, false, 17⟩, ⟨True, false, 18⟩⟩),
  (⟨⟨False, false, 19⟩, ⟨True, false, 12⟩⟩),
  (⟨⟨False, false, 20⟩, ⟨True, false, 21⟩⟩),
  (⟨⟨False, false, 22⟩, ⟨True, false, 20⟩⟩),
  (⟨⟨False, false, 23⟩, ⟨True, false, 24⟩⟩),
  (⟨⟨False, false, 25⟩, ⟨False, false, 67⟩⟩),
  (⟨⟨False, false, 27⟩, ⟨True, false, 6⟩⟩),
  (⟨⟨False, false, 20⟩, ⟨True, true, 28⟩⟩),
  (⟨⟨True, true, 17⟩, ⟨False, false, 67⟩⟩),
  (⟨⟨False, false, 29⟩, ⟨True, false, 30⟩⟩),
  (⟨⟨False, false, 31⟩, ⟨True, false, 32⟩⟩),
  (⟨⟨True, true, 49⟩, ⟨True, true, 34⟩⟩),
  (⟨⟨False, false, 35⟩, ⟨False, false, 70⟩⟩),
  (⟨⟨False, false, 37⟩, ⟨True, false, 38⟩⟩),
  (⟨⟨True, true, 17⟩, ⟨True, false, 39⟩⟩),
  (⟨⟨False, false, 3⟩, ⟨True, false, 5⟩⟩),
  (⟨⟨False, false, 40⟩, ⟨True, false, 41⟩⟩),
  (⟨⟨False, false, 42⟩, ⟨True, false, 26⟩⟩),
  (⟨⟨False, false, 43⟩, ⟨True, false, 44⟩⟩),
  (⟨⟨False, false, 18⟩, ⟨True, false, 45⟩⟩),
  (⟨⟨False, false, 46⟩, ⟨True, false, 34⟩⟩),
  (⟨⟨False, false, 47⟩, ⟨True, false, 48⟩⟩),
  (⟨⟨True, false, 26⟩, ⟨False, false, 51⟩⟩),
  (⟨⟨False, true, 11⟩, ⟨False, false, 74⟩⟩),
  (⟨⟨False, false, 52⟩, ⟨True, false, 33⟩⟩),
  (⟨⟨False, false, 53⟩, ⟨True, false, 54⟩⟩),
  (⟨⟨True, true, 55⟩, ⟨False, false, 67⟩⟩),
  (⟨⟨False, false, 51⟩, ⟨True, false, 36⟩⟩),
  (⟨⟨False, false, 47⟩, ⟨True, false, 34⟩⟩),
  (⟨⟨True, false, 67⟩, ⟨False, true, 50⟩⟩),
  (⟨⟨False, true, 13⟩, ⟨True, false, 40⟩⟩),
  (⟨⟨False, false, 18⟩, ⟨True, true, 57⟩⟩),
  (⟨⟨False, false, 58⟩, ⟨True, false, 12⟩⟩),
  (⟨⟨False, false, 59⟩, ⟨True, false, 42⟩⟩),
  (⟨⟨False, false, 60⟩, ⟨True, false, 61⟩⟩),
  (⟨⟨False, false, 62⟩, ⟨True, false, 10⟩⟩),
  (⟨⟨False, false, 63⟩, ⟨True, false, 64⟩⟩),
  (⟨⟨False, false, 65⟩, ⟨False, false, 66⟩⟩),
  (⟨⟨True, false, 52⟩, ⟨False, false, 66⟩⟩),
  (⟨⟨False, false, 68⟩, ⟨False, false, 36⟩⟩),
  (⟨⟨False, false, 69⟩, ⟨True, false, 49⟩⟩),
  (⟨⟨False, false, 36⟩, ⟨True, false, 50⟩⟩),
  (⟨⟨False, false, 70⟩, ⟨True, false, 51⟩⟩),
  (⟨⟨False, false, 49⟩, ⟨True, false, 52⟩⟩),
  (⟨⟨False, false, 71⟩, ⟨True, true, 72⟩⟩),
  (⟨⟨False, false, 73⟩, ⟨False, false, 56⟩⟩),
  (⟨⟨True, false, 49⟩, ⟨False, false, 66⟩⟩),
  (⟨⟨False, false, 74⟩, ⟨True, false, 56⟩⟩),
  (⟨⟨False, false, 75⟩, ⟨True, false, 76⟩⟩),
  (⟨⟨False, false, 77⟩, ⟨True, false, 78⟩⟩),
  (⟨⟨False, false, 79⟩, ⟨True, false, 59⟩⟩),
  (⟨⟨False, false, 80⟩, ⟨True, false, 41⟩⟩),
  (⟨⟨False, false, 81⟩, ⟨True, false, 82⟩⟩),
  (⟨⟨False, false, 83⟩, ⟨True, false, 57⟩⟩),
  (⟨⟨False, false, 10⟩, ⟨True, false, 31⟩⟩),
  (⟨⟨False, false, 84⟩, ⟨True, false, 85⟩⟩),
  (⟨⟨True, true, 38⟩, ⟨True, false, 86⟩⟩),
  (⟨⟨False, false, 50⟩, ⟨True, false, 66⟩⟩),
  (⟨⟨False, false, 26⟩, ⟨True, false, 67⟩⟩),
  (⟨⟨False, false, 87⟩, ⟨False, false, 88⟩⟩),
  (⟨⟨False, false, 67⟩, ⟨True, false, 69⟩⟩),
  (⟨⟨False, false, 56⟩, ⟨True, false, 70⟩⟩),
  (⟨⟨True, true, 89⟩, ⟨True, false, 72⟩⟩),
  (⟨⟨False, false, 38⟩, ⟨False, false, 88⟩⟩),
  (⟨⟨True, true, 55⟩, ⟨False, false, 88⟩⟩),
  (⟨⟨False, false, 90⟩, ⟨True, false, 74⟩⟩),
  (⟨⟨False, false, 91⟩, ⟨True, false, 6⟩⟩),
  (⟨⟨False, false, 92⟩, ⟨True, true, 93⟩⟩),
  (⟨⟨True, false, 101⟩, ⟨False, false, 51⟩⟩),
  (⟨⟨False, true, 94⟩, ⟨False, false, 102⟩⟩),
  (⟨⟨True, false, 95⟩, ⟨True, false, 79⟩⟩),
  (⟨⟨True, true, 17⟩, ⟨True, false, 96⟩⟩),
  (⟨⟨False, false, 82⟩, ⟨True, true, 97⟩⟩),
  (⟨⟨False, false, 98⟩, ⟨True, false, 12⟩⟩),
  (⟨⟨False, false, 99⟩, ⟨True, false, 100⟩⟩),
  (⟨⟨True, false, 33⟩, ⟨False, false, 66⟩⟩),
  (⟨⟨False, false, 68⟩, ⟨False, false, 50⟩⟩),
  (⟨⟨True, true, 17⟩, ⟨True, false, 17⟩⟩),
  (⟨⟨True, true, 89⟩, ⟨True, false, 103⟩⟩),
  (⟨⟨False, false, 33⟩, ⟨True, false, 88⟩⟩),
  (⟨⟨True, true, 104⟩, ⟨False, false, 51⟩⟩),
  (⟨⟨False, false, 105⟩, ⟨True, false, 90⟩⟩),
  (⟨⟨False, false, 9⟩, ⟨True, false, 41⟩⟩),
  (⟨⟨False, false, 106⟩, ⟨True, false, 28⟩⟩),
  (⟨⟨False, false, 107⟩, ⟨True, false, 108⟩⟩),
  (⟨⟨False, false, 54⟩, ⟨True, true, 109⟩⟩),
  (⟨⟨True, true, 110⟩, ⟨False, false, 79⟩⟩),
  (⟨⟨False, true, 111⟩, ⟨True, true, 24⟩⟩),
  (⟨⟨False, false, 112⟩, ⟨True, false, 113⟩⟩),
  (⟨⟨False, false, 18⟩, ⟨False, false, 67⟩⟩),
  (⟨⟨False, false, 23⟩, ⟨True, false, 114⟩⟩),
  (⟨⟨False, false, 25⟩, ⟨True, false, 99⟩⟩),
  (⟨⟨False, false, 88⟩, ⟨True, false, 101⟩⟩),
  (⟨⟨False, false, 66⟩, ⟨True, false, 102⟩⟩),
  (⟨⟨False, false, 55⟩, ⟨True, false, 115⟩⟩),
  (⟨⟨True, true, 116⟩, ⟨True, true, 104⟩⟩),
  (⟨⟨False, false, 117⟩, ⟨True, false, 105⟩⟩),
  (⟨⟨False, false, 118⟩, ⟨True, false, 119⟩⟩),
  (⟨⟨False, false, 96⟩, ⟨True, false, 120⟩⟩),
  (⟨⟨False, false, 121⟩, ⟨True, true, 122⟩⟩),
  (⟨⟨False, false, 11⟩, ⟨True, false, 20⟩⟩),
  (⟨⟨False, true, 123⟩, ⟨False, true, 124⟩⟩),
  (⟨⟨False, false, 91⟩, ⟨True, false, 98⟩⟩),
  (⟨⟨False, false, 107⟩, ⟨True, false, 5⟩⟩),
  (⟨⟨False, false, 125⟩, ⟨True, false, 18⟩⟩),
  (⟨⟨False, false, 60⟩, ⟨True, true, 111⟩⟩),
  (⟨⟨True, true, 126⟩, ⟨False, false, 51⟩⟩),
  (⟨⟨False, false, 127⟩, ⟨True, true, 116⟩⟩),
  (⟨⟨False, true, 128⟩, ⟨True, false, 110⟩⟩),
  (⟨⟨False, false, 129⟩, ⟨True, false, 130⟩⟩),
  (⟨⟨False, false, 40⟩, ⟨True, true, 27⟩⟩),
  (⟨⟨False, false, 18⟩, ⟨True, false, 82⟩⟩),
  (⟨⟨False, false, 107⟩, ⟨True, false, 131⟩⟩),
  (⟨⟨False, false, 132⟩, ⟨True, true, 108⟩⟩),
  (⟨⟨False, true, 117⟩, ⟨True, true, 123⟩⟩),
  (⟨⟨False, true, 133⟩, ⟨True, false, 124⟩⟩),
  (⟨⟨False, false, 120⟩, ⟨True, true, 97⟩⟩),
  (⟨⟨True, true, 126⟩, ⟨True, true, 134⟩⟩),
  (⟨⟨False, false, 135⟩, ⟨True, true, 136⟩⟩),
  (⟨⟨True, true, 134⟩, ⟨True, true, 128⟩⟩),
  (⟨⟨False, false, 137⟩, ⟨True, false, 75⟩⟩),
  (⟨⟨False, false, 138⟩, ⟨True, false, 25⟩⟩),
  (⟨⟨False, false, 139⟩, ⟨True, false, 41⟩⟩),
  (⟨⟨False, false, 140⟩, ⟨True, false, 141⟩⟩),
  (⟨⟨True, true, 116⟩, ⟨True, false, 95⟩⟩),
  (⟨⟨False, false, 128⟩, ⟨False, true, 127⟩⟩),
  (⟨⟨False, true, 136⟩, ⟨True, false, 142⟩⟩),
  (⟨⟨False, true, 127⟩, ⟨True, true, 127⟩⟩),
  (⟨⟨False, false, 143⟩, ⟨True, true, 7⟩⟩),
  (⟨⟨False, false, 119⟩, ⟨True, false, 39⟩⟩),
  (⟨⟨False, false, 39⟩, ⟨True, false, 6⟩⟩),
  (⟨⟨False, false, 144⟩, ⟨True, false, 145⟩⟩),
  (⟨⟨False, false, 146⟩, ⟨True, false, 125⟩⟩),
  (⟨⟨False, true, 116⟩, ⟨True, false, 147⟩⟩),
  (⟨⟨False, false, 148⟩, ⟨True, false, 146⟩⟩),
  (⟨⟨False, false, 149⟩, ⟨True, false, 150⟩⟩),
  (⟨⟨False, false, 78⟩, ⟨True, false, 81⟩⟩),
  (⟨⟨False, false, 18⟩, ⟨True, false, 91⟩⟩),
  (⟨⟨False, true, 116⟩, ⟨True, false, 151⟩⟩),
  (⟨⟨False, false, 80⟩, ⟨True, false, 6⟩⟩),
  (⟨⟨False, false, 152⟩, ⟨True, false, 153⟩⟩),
  (⟨⟨False, false, 154⟩, ⟨True, false, 155⟩⟩),
  (⟨⟨False, false, 156⟩, ⟨True, false, 142⟩⟩),
  (⟨⟨True, true, 126⟩, ⟨True, false, 150⟩⟩),
  (⟨⟨False, false, 32⟩, ⟨True, false, 55⟩⟩),
  (⟨⟨True, true, 116⟩, ⟨True, true, 94⟩⟩),
  (⟨⟨False, false, 157⟩, ⟨True, false, 158⟩⟩),
  (⟨⟨False, false, 159⟩, ⟨True, false, 160⟩⟩),
  (⟨⟨False, false, 161⟩, ⟨True, false, 154⟩⟩),
  (⟨⟨True, true, 89⟩, ⟨True, false, 162⟩⟩),
  (⟨⟨True, true, 55⟩, ⟨True, false, 163⟩⟩),
  (⟨⟨False, false, 16⟩, ⟨True, false, 164⟩⟩),
  (⟨⟨True, true, 126⟩, ⟨True, false, 89⟩⟩),
  (⟨⟨False, false, 161⟩, ⟨False, false, 70⟩⟩),
  (⟨⟨False, false, 165⟩, ⟨True, false, 166⟩⟩),
  (⟨⟨False, false, 191⟩, ⟨True, false, 155⟩⟩),
  (⟨⟨False, false, 109⟩, ⟨True, false, 167⟩⟩),
  (⟨⟨False, false, 168⟩, ⟨True, false, 169⟩⟩),
  (⟨⟨False, false, 170⟩, ⟨False, false, 102⟩⟩),
  (⟨⟨False, false, 77⟩, ⟨True, false, 64⟩⟩),
  (⟨⟨False, false, 171⟩, ⟨True, false, 172⟩⟩),
  (⟨⟨True, true, 89⟩, ⟨True, false, 173⟩⟩),
  (⟨⟨False, false, 174⟩, ⟨True, false, 175⟩⟩),
  (⟨⟨True, true, 126⟩, ⟨False, false, 50⟩⟩),
  (⟨⟨False, false, 176⟩, ⟨True, false, 177⟩⟩),
  (⟨⟨False, false, 89⟩, ⟨False, false, 42⟩⟩),
  (⟨⟨False, false, 178⟩, ⟨False, false, 90⟩⟩),
  (⟨⟨False, false, 179⟩, ⟨True, false, 28⟩⟩),
  (⟨⟨False, false, 180⟩, ⟨False, false, 102⟩⟩),
  (⟨⟨False, true, 32⟩, ⟨False, false, 33⟩⟩),
  (⟨⟨False, false, 181⟩, ⟨True, false, 20⟩⟩),
  (⟨⟨False, false, 182⟩, ⟨True, false, 1⟩⟩),
  (⟨⟨False, false, 10⟩, ⟨True, false, 155⟩⟩),
  (⟨⟨False, false, 122⟩, ⟨True, false, 183⟩⟩),
  (⟨⟨False, false, 97⟩, ⟨True, false, 184⟩⟩),
  (⟨⟨False, false, 185⟩, ⟨True, false, 186⟩⟩),
  (⟨⟨False, false, 93⟩, ⟨True, false, 187⟩⟩),
  (⟨⟨False, false, 188⟩, ⟨True, false, 137⟩⟩),
  (⟨⟨False, false, 111⟩, ⟨True, false, 25⟩⟩),
  (⟨⟨False, false, 189⟩, ⟨True, false, 148⟩⟩),
  (⟨⟨False, false, 190⟩, ⟨True, false, 146⟩⟩),
  (⟨⟨False, false, 114⟩, ⟨True, false, 139⟩⟩)
]
theorem machineRows_length : machineRows.size = 191 := by decide
def tableRow (q : Nat) (b : Bool) : Row :=
  let p := machineRows[q]!
  if b then p.2 else p.1
/-- Packed bi-infinite tape: left's low bit is nearest the head; rightTape's low
bit is scanned. Beyond either finite numeral, the tape is blank. -/
structure Config where
  q : Nat
  head : Int
  left : Nat
  rightTape : Nat
  deriving Repr, DecidableEq, Inhabited
def blank : Config := ⟨0, 0, 0, 0⟩
def bit (b : Bool) : Nat := if b then 1 else 0
def machineStep (c : Config) : Config := Id.run do
  let b := c.rightTape % 2 == 1
  let r := tableRow c.q b
  if r.right then
    return ⟨r.next, c.head + 1, 2*c.left + bit r.write, c.rightTape / 2⟩
  else
    let prev := c.left % 2
    return ⟨r.next, c.head - 1, c.left / 2,
      prev + 2*bit r.write + 4*(c.rightTape / 2)⟩
def replay : Nat → Config → Config
  | 0, c => c
  | n+1, c => replay n (machineStep c)
/-- Blank replay checkpoints every 100 transitions, then at PC22 step 15,940 and its later handoff at step 15,978. -/
def checkpoints : Array Config := #[
  (⟨0, 0, 0, 0⟩),
  (⟨127, -4, 74131, 15⟩),
  (⟨136, -10, 2196, 1010⟩),
  (⟨42, -22, 2, 4137881⟩),
  (⟨136, -8, 348049, 252⟩),
  (⟨127, -4, 81067795, 15⟩),
  (⟨136, -32, 577, 4237030058⟩),
  (⟨127, -16, 205542735, 64651⟩),
  (⟨28, -30, 54021, 1059257514⟩),
  (⟨26, -38, 339, 271169923744⟩),
  (⟨105, -48, 1, 277678001882010⟩),
  (⟨123, -46, 5, 69419500466150⟩),
  (⟨127, -44, 101, 17354875114489⟩),
  (⟨127, -50, 73, 1110712007310953⟩),
  (⟨127, -48, 298, 277678001825690⟩),
  (⟨59, -48, 298, 277678001827738⟩),
  (⟨51, -40, 109235, 1084679694631⟩),
  (⟨127, -32, 27964415, 4237030057⟩),
  (⟨127, -18, 458168968531, 258607⟩),
  (⟨127, -20, 114542244180, 1034431⟩),
  (⟨136, -30, 447401976, 1059257514⟩),
  (⟨110, -46, 27317, 69419500444659⟩),
  (⟨95, -58, 6, 284342273817156331⟩),
  (⟨156, -22, 1833602902101, 4137724⟩),
  (⟨116, -42, 6995303, 4338718777599⟩),
  (⟨95, -66, 1, 72791622107934408362⟩),
  (⟨156, -22, 29341824056405, 4137724⟩),
  (⟨127, -30, 183335976952, 1059257514⟩),
  (⟨133, -58, 2730, 284342273821373279⟩),
  (⟨167, -26, 11733676588421, 66203594⟩),
  (⟨124, -54, 174846, 17771392113573786⟩),
  (⟨59, -54, 174846, 17771392113049549⟩),
  (⟨116, -40, 11458796031, 1084679694399⟩),
  (⟨95, -74, 0, 18634655259631605776043⟩),
  (⟨135, -32, 11733828894719, 4237030056⟩),
  (⟨117, -68, 170, 291166488397384308733⟩),
  (⟨56, -40, 45835269119, 1084679693823⟩),
  (⟨49, -30, 46935228547071, 1059257513⟩),
  (⟨124, -60, 175486, 1137369095168065131⟩),
  (⟨56, -44, 11500760319, 17354875101183⟩),
  (⟨49, -30, 188428108955647, 1059257513⟩),
  (⟨95, -64, 43951, 18197905522689046958⟩),
  (⟨56, -40, 737390837759, 1084679693823⟩),
  (⟨163, -24, 48325556822867877, 16550898⟩),
  (⟨95, -68, 10997, 291166488363024770750⟩),
  (⟨179, -30, 3023101650534399, 1059257513⟩),
  (⟨127, -20, 3095650386430655060, 1034431⟩),
  (⟨95, -76, 171, 74538621020934342553518⟩),
  (⟨127, -18, 49553015440492460371, 258607⟩),
  (⟨116, -38, 47257351094271, 271169923455⟩),
  (⟨95, -82, 2, 4770471745339797943285243⟩),
  (⟨116, -40, 47268175544319, 1084679694335⟩),
  (⟨133, -64, 2817396, 18197905514099113971⟩),
  (⟨49, -50, 46160242687, 1110712007000063⟩),
  (⟨124, -68, 704430, 291166488363024777114⟩),
  (⟨56, -44, 11818386063359, 17354875101183⟩),
  (⟨127, -16, 3172468011496319722831, 64651⟩),
  (⟨124, -82, 171, 4770471745339797949492606⟩),
  (⟨136, -24, 49572718688862207973, 16550898⟩),
  (⟨116, -58, 2885506687, 284342273657798655⟩),
  (⟨49, -62, 180344167, 4549476380672262143⟩),
  (⟨124, -68, 11271850, 291166488363024777209⟩),
  (⟨56, -48, 11819392696319, 277678001618943⟩),
  (⟨142, -16, 50763905089275659535695, 64651⟩),
  (⟨128, -44, 189110283141119, 17354875091967⟩),
  (⟨70, -68, 11271851, 291166488019427393532⟩),
  (⟨127, -14, 203049481950810532025663, 16162⟩),
  (⟨128, -52, 738689712127, 4442848022495231⟩),
  (⟨51, -68, 11271510, 291166487976477720574⟩),
  (⟨127, -18, 12689825321139144921427, 258607⟩),
  (⟨70, -56, 46165315583, 71085568359923711⟩),
  (⟨127, -16, 50759301284556579947855, 64651⟩),
  (⟨116, -66, 45077863, 72791621994119430143⟩),
  (⟨136, -24, 198254542493220601669, 16550898⟩),
  (⟨128, -68, 11269465, 291166488002247524351⟩),
  (⟨51, -52, 738555723775, 4442848022102015⟩),
  (⟨136, -32, 774244477320560634, 4237030050⟩),
  (⟨70, -36, 48390279832535039, 67792480811⟩),
  (⟨127, -32, 774244477320560638, 4237030050⟩),
  (⟨110, -82, 687, 4770471739006610973913941⟩),
  (⟨163, -24, 198110673595749366341, 16550898⟩),
  (⟨70, -70, 2815321, 1164665952008990097407⟩),
  (⟨147, -20, 3169770777531989877844, 1034431⟩),
  (⟨116, -64, 180006143, 18197905498529857535⟩),
  (⟨136, -22, 791675393596484222229, 4137724⟩),
  (⟨128, -72, 703148, 4658663808035960389631⟩),
  (⟨51, -48, 11796882653183, 277678001381375⟩),
  (⟨116, -38, 12056591675162623, 271169923223⟩),
  (⟨179, -30, 3086487468841631741, 1059257512⟩),
  (⟨128, -48, 11774015307775, 277678001405951⟩),
  (⟨51, -72, 701785, 4658663807623643529215⟩),
  (⟨136, -24, 196767897219351181893, 16550898⟩),
  (⟨70, -48, 11728280616959, 277678001405951⟩),
  (⟨136, -30, 3074498394052362233, 1059257512⟩),
  (⟨123, -84, 170, 19081886956026443895667925⟩),
  (⟨173, -28, 12297993576209448900, 264814378⟩),
  (⟨50, -48, 11728280616959, 277678022197247⟩),
  (⟨128, -46, 46913122467839, 69419505549311⟩),
  (⟨124, -78, 10922, 298154502661085834772466⟩),
  (⟨33, -44, 187649268645887, 17354876157951⟩),
  (⟨116, -62, 3042263039, 4549476655550169087⟩),
  (⟨49, -54, 778819338239, 17771393286406143⟩),
  (⟨116, -60, 48765730815, 1137369170329993215⟩),
  (⟨90, -64, 3047858175, 18197906656560414719⟩),
  (⟨169, -26, 837788876081037574142, 66203598⟩),
  (⟨124, -86, 2906, 76327552104777221398330986⟩),
  (⟨163, -24, 13404676060492129632241, 16550899⟩),
  (⟨116, -74, 11883935, 18634656240396004229119⟩),
  (⟨127, -20, 214081958965179291008924, 1034431⟩),
  (⟨133, -96, 10, 78159413355291874711891244373⟩),
  (⟨136, -24, 53520705914076936536049, 16550899⟩),
  (⟨110, -90, 725, 1221240831370592533159607530⟩),
  (⟨151, -18, 3425325178500923938308019, 258607⟩),
  (⟨95, -90, 682, 1221240824453063505518525674⟩),
  (⟨135, -22, 201492056134872522031067, 4137724⟩),
  (⟨133, -100, 2, 1250550601878753788216148088149⟩),
  (⟨136, -28, 15741359719954056740862, 264814390⟩),
  (⟨51, -82, 873820, 4770471960386680156848127⟩),
  (⟨116, -26, 62965438879816226963433, 66203597⟩),
  (⟨51, -90, 3413, 1221240821282529367849697082⟩),
  (⟨116, -40, 3074524782331428863, 1084679742719⟩),
  (⟨49, -64, 183255957503, 18197906338732834815⟩),
  (⟨116, -70, 11498110975, 1164666005678901428223⟩),
  (⟨66, -36, 197536042430794563583, 67792483919⟩),
  (⟨123, -88, 43861, 305310205320632341962424307⟩),
  (⟨142, -16, 207131553227912840304641743, 64651⟩),
  (⟨50, -72, 2874527743, 4658664033710721990655⟩),
  (⟨128, -46, 192906291436322815, 69419503714303⟩),
  (⟨66, -72, 2874527743, 4658663998526349901823⟩),
  (⟨128, -52, 3014160803692543, 4442848204161023⟩),
  (⟨51, -62, 2943516409855, 4549476509521281023⟩),
  (⟨116, -54, 750616401936383, 17771392615317503⟩),
  (⟨101, -58, 46913525121023, 284342283992563711⟩),
  (⟨116, -80, 89478975, 1192617979119145947496447⟩),
  (⟨51, -34, 6296523171423336792063, 16948120703⟩),
  (⟨128, -74, 5726654463, 18634655782999167074303⟩),
  (⟨102, -48, 384309275599568895, 277678003322879⟩),
  (⟨128, -84, 5592435, 19081887089445582856519679⟩),
  (⟨56, -38, 393532698213958549503, 271169918975⟩),
  (⟨128, -58, 375302026952703, 284342268960178175⟩),
  (⟨70, -64, 5864094171135, 18197905007292973055⟩),
  (⟨128, -38, 393532698213958549503, 271169915903⟩),
  (⟨51, -76, 1431663615, 74538618346922064216063⟩),
  (⟨128, -32, 25186092685693347168255, 4237029903⟩),
  (⟨49, -82, 22369743, 4770473285570870510616575⟩),
  (⟨116, -64, 23479218864127, 18197911398204309503⟩),
  (⟨70, -62, 93916875456511, 4549477815191339007⟩),
  (⟨128, -42, 98478981598687526911, 4338720145407⟩),
  (⟨51, -72, 91715698687, 4658665177202814877695⟩),
  (⟨116, -50, 384309275599568895, 1110712332058623⟩),
  (⟨70, -72, 91626471423, 4658665142018442788863⟩),
  (⟨128, -34, 25186092685693347168255, 16948125055⟩),
  (⟨56, -92, 87381, 4884964404616898444647202803⟩),
  (⟨127, -24, 25790558910149987500294136, 16550903⟩),
  (⟨36, -76, 5726654463, 74538634953945690144767⟩),
  (⟨128, -42, 98383174553489637375, 4338719588351⟩),
  (⟨66, -84, 22369743, 19081889971749344373637119⟩),
  (⟨128, -46, 6148948409593102335, 69419511316479⟩),
  (⟨51, -72, 91626471423, 4658664332777884745727⟩),
  (⟨128, -40, 393532698213958549503, 1084679815167⟩),
  (⟨156, -22, 103162235640599950001176575, 4137724⟩),
  (⟨50, -60, 375302026952703, 1137369178919927807⟩)
]
theorem checkpoints_size : checkpoints.size = 162 := by decide

theorem replay_add (m n : Nat) (c : Config) :
    replay (m+n) c = replay n (replay m c) := by
  induction m generalizing c with
  | zero => simp [replay]
  | succ m ih =>
    rw [show (m+1)+n = (m+n)+1 by omega, replay, ih (machineStep c)]
    simp [replay]

theorem chunk_0 : replay 100 checkpoints[0]! = checkpoints[1]! := by native_decide
theorem chunk_1 : replay 100 checkpoints[1]! = checkpoints[2]! := by native_decide
theorem chunk_2 : replay 100 checkpoints[2]! = checkpoints[3]! := by native_decide
theorem chunk_3 : replay 100 checkpoints[3]! = checkpoints[4]! := by native_decide
theorem chunk_4 : replay 100 checkpoints[4]! = checkpoints[5]! := by native_decide
theorem chunk_5 : replay 100 checkpoints[5]! = checkpoints[6]! := by native_decide
theorem chunk_6 : replay 100 checkpoints[6]! = checkpoints[7]! := by native_decide
theorem chunk_7 : replay 100 checkpoints[7]! = checkpoints[8]! := by native_decide
theorem chunk_8 : replay 100 checkpoints[8]! = checkpoints[9]! := by native_decide
theorem chunk_9 : replay 100 checkpoints[9]! = checkpoints[10]! := by native_decide
theorem chunk_10 : replay 100 checkpoints[10]! = checkpoints[11]! := by native_decide
theorem chunk_11 : replay 100 checkpoints[11]! = checkpoints[12]! := by native_decide
theorem chunk_12 : replay 100 checkpoints[12]! = checkpoints[13]! := by native_decide
theorem chunk_13 : replay 100 checkpoints[13]! = checkpoints[14]! := by native_decide
theorem chunk_14 : replay 100 checkpoints[14]! = checkpoints[15]! := by native_decide
theorem chunk_15 : replay 100 checkpoints[15]! = checkpoints[16]! := by native_decide
theorem chunk_16 : replay 100 checkpoints[16]! = checkpoints[17]! := by native_decide
theorem chunk_17 : replay 100 checkpoints[17]! = checkpoints[18]! := by native_decide
theorem chunk_18 : replay 100 checkpoints[18]! = checkpoints[19]! := by native_decide
theorem chunk_19 : replay 100 checkpoints[19]! = checkpoints[20]! := by native_decide
theorem chunk_20 : replay 100 checkpoints[20]! = checkpoints[21]! := by native_decide
theorem chunk_21 : replay 100 checkpoints[21]! = checkpoints[22]! := by native_decide
theorem chunk_22 : replay 100 checkpoints[22]! = checkpoints[23]! := by native_decide
theorem chunk_23 : replay 100 checkpoints[23]! = checkpoints[24]! := by native_decide
theorem chunk_24 : replay 100 checkpoints[24]! = checkpoints[25]! := by native_decide
theorem chunk_25 : replay 100 checkpoints[25]! = checkpoints[26]! := by native_decide
theorem chunk_26 : replay 100 checkpoints[26]! = checkpoints[27]! := by native_decide
theorem chunk_27 : replay 100 checkpoints[27]! = checkpoints[28]! := by native_decide
theorem chunk_28 : replay 100 checkpoints[28]! = checkpoints[29]! := by native_decide
theorem chunk_29 : replay 100 checkpoints[29]! = checkpoints[30]! := by native_decide
theorem chunk_30 : replay 100 checkpoints[30]! = checkpoints[31]! := by native_decide
theorem chunk_31 : replay 100 checkpoints[31]! = checkpoints[32]! := by native_decide
theorem chunk_32 : replay 100 checkpoints[32]! = checkpoints[33]! := by native_decide
theorem chunk_33 : replay 100 checkpoints[33]! = checkpoints[34]! := by native_decide
theorem chunk_34 : replay 100 checkpoints[34]! = checkpoints[35]! := by native_decide
theorem chunk_35 : replay 100 checkpoints[35]! = checkpoints[36]! := by native_decide
theorem chunk_36 : replay 100 checkpoints[36]! = checkpoints[37]! := by native_decide
theorem chunk_37 : replay 100 checkpoints[37]! = checkpoints[38]! := by native_decide
theorem chunk_38 : replay 100 checkpoints[38]! = checkpoints[39]! := by native_decide
theorem chunk_39 : replay 100 checkpoints[39]! = checkpoints[40]! := by native_decide
theorem chunk_40 : replay 100 checkpoints[40]! = checkpoints[41]! := by native_decide
theorem chunk_41 : replay 100 checkpoints[41]! = checkpoints[42]! := by native_decide
theorem chunk_42 : replay 100 checkpoints[42]! = checkpoints[43]! := by native_decide
theorem chunk_43 : replay 100 checkpoints[43]! = checkpoints[44]! := by native_decide
theorem chunk_44 : replay 100 checkpoints[44]! = checkpoints[45]! := by native_decide
theorem chunk_45 : replay 100 checkpoints[45]! = checkpoints[46]! := by native_decide
theorem chunk_46 : replay 100 checkpoints[46]! = checkpoints[47]! := by native_decide
theorem chunk_47 : replay 100 checkpoints[47]! = checkpoints[48]! := by native_decide
theorem chunk_48 : replay 100 checkpoints[48]! = checkpoints[49]! := by native_decide
theorem chunk_49 : replay 100 checkpoints[49]! = checkpoints[50]! := by native_decide
theorem chunk_50 : replay 100 checkpoints[50]! = checkpoints[51]! := by native_decide
theorem chunk_51 : replay 100 checkpoints[51]! = checkpoints[52]! := by native_decide
theorem chunk_52 : replay 100 checkpoints[52]! = checkpoints[53]! := by native_decide
theorem chunk_53 : replay 100 checkpoints[53]! = checkpoints[54]! := by native_decide
theorem chunk_54 : replay 100 checkpoints[54]! = checkpoints[55]! := by native_decide
theorem chunk_55 : replay 100 checkpoints[55]! = checkpoints[56]! := by native_decide
theorem chunk_56 : replay 100 checkpoints[56]! = checkpoints[57]! := by native_decide
theorem chunk_57 : replay 100 checkpoints[57]! = checkpoints[58]! := by native_decide
theorem chunk_58 : replay 100 checkpoints[58]! = checkpoints[59]! := by native_decide
theorem chunk_59 : replay 100 checkpoints[59]! = checkpoints[60]! := by native_decide
theorem chunk_60 : replay 100 checkpoints[60]! = checkpoints[61]! := by native_decide
theorem chunk_61 : replay 100 checkpoints[61]! = checkpoints[62]! := by native_decide
theorem chunk_62 : replay 100 checkpoints[62]! = checkpoints[63]! := by native_decide
theorem chunk_63 : replay 100 checkpoints[63]! = checkpoints[64]! := by native_decide
theorem chunk_64 : replay 100 checkpoints[64]! = checkpoints[65]! := by native_decide
theorem chunk_65 : replay 100 checkpoints[65]! = checkpoints[66]! := by native_decide
theorem chunk_66 : replay 100 checkpoints[66]! = checkpoints[67]! := by native_decide
theorem chunk_67 : replay 100 checkpoints[67]! = checkpoints[68]! := by native_decide
theorem chunk_68 : replay 100 checkpoints[68]! = checkpoints[69]! := by native_decide
theorem chunk_69 : replay 100 checkpoints[69]! = checkpoints[70]! := by native_decide
theorem chunk_70 : replay 100 checkpoints[70]! = checkpoints[71]! := by native_decide
theorem chunk_71 : replay 100 checkpoints[71]! = checkpoints[72]! := by native_decide
theorem chunk_72 : replay 100 checkpoints[72]! = checkpoints[73]! := by native_decide
theorem chunk_73 : replay 100 checkpoints[73]! = checkpoints[74]! := by native_decide
theorem chunk_74 : replay 100 checkpoints[74]! = checkpoints[75]! := by native_decide
theorem chunk_75 : replay 100 checkpoints[75]! = checkpoints[76]! := by native_decide
theorem chunk_76 : replay 100 checkpoints[76]! = checkpoints[77]! := by native_decide
theorem chunk_77 : replay 100 checkpoints[77]! = checkpoints[78]! := by native_decide
theorem chunk_78 : replay 100 checkpoints[78]! = checkpoints[79]! := by native_decide
theorem chunk_79 : replay 100 checkpoints[79]! = checkpoints[80]! := by native_decide
theorem chunk_80 : replay 100 checkpoints[80]! = checkpoints[81]! := by native_decide
theorem chunk_81 : replay 100 checkpoints[81]! = checkpoints[82]! := by native_decide
theorem chunk_82 : replay 100 checkpoints[82]! = checkpoints[83]! := by native_decide
theorem chunk_83 : replay 100 checkpoints[83]! = checkpoints[84]! := by native_decide
theorem chunk_84 : replay 100 checkpoints[84]! = checkpoints[85]! := by native_decide
theorem chunk_85 : replay 100 checkpoints[85]! = checkpoints[86]! := by native_decide
theorem chunk_86 : replay 100 checkpoints[86]! = checkpoints[87]! := by native_decide
theorem chunk_87 : replay 100 checkpoints[87]! = checkpoints[88]! := by native_decide
theorem chunk_88 : replay 100 checkpoints[88]! = checkpoints[89]! := by native_decide
theorem chunk_89 : replay 100 checkpoints[89]! = checkpoints[90]! := by native_decide
theorem chunk_90 : replay 100 checkpoints[90]! = checkpoints[91]! := by native_decide
theorem chunk_91 : replay 100 checkpoints[91]! = checkpoints[92]! := by native_decide
theorem chunk_92 : replay 100 checkpoints[92]! = checkpoints[93]! := by native_decide
theorem chunk_93 : replay 100 checkpoints[93]! = checkpoints[94]! := by native_decide
theorem chunk_94 : replay 100 checkpoints[94]! = checkpoints[95]! := by native_decide
theorem chunk_95 : replay 100 checkpoints[95]! = checkpoints[96]! := by native_decide
theorem chunk_96 : replay 100 checkpoints[96]! = checkpoints[97]! := by native_decide
theorem chunk_97 : replay 100 checkpoints[97]! = checkpoints[98]! := by native_decide
theorem chunk_98 : replay 100 checkpoints[98]! = checkpoints[99]! := by native_decide
theorem chunk_99 : replay 100 checkpoints[99]! = checkpoints[100]! := by native_decide
theorem chunk_100 : replay 100 checkpoints[100]! = checkpoints[101]! := by native_decide
theorem chunk_101 : replay 100 checkpoints[101]! = checkpoints[102]! := by native_decide
theorem chunk_102 : replay 100 checkpoints[102]! = checkpoints[103]! := by native_decide
theorem chunk_103 : replay 100 checkpoints[103]! = checkpoints[104]! := by native_decide
theorem chunk_104 : replay 100 checkpoints[104]! = checkpoints[105]! := by native_decide
theorem chunk_105 : replay 100 checkpoints[105]! = checkpoints[106]! := by native_decide
theorem chunk_106 : replay 100 checkpoints[106]! = checkpoints[107]! := by native_decide
theorem chunk_107 : replay 100 checkpoints[107]! = checkpoints[108]! := by native_decide
theorem chunk_108 : replay 100 checkpoints[108]! = checkpoints[109]! := by native_decide
theorem chunk_109 : replay 100 checkpoints[109]! = checkpoints[110]! := by native_decide
theorem chunk_110 : replay 100 checkpoints[110]! = checkpoints[111]! := by native_decide
theorem chunk_111 : replay 100 checkpoints[111]! = checkpoints[112]! := by native_decide
theorem chunk_112 : replay 100 checkpoints[112]! = checkpoints[113]! := by native_decide
theorem chunk_113 : replay 100 checkpoints[113]! = checkpoints[114]! := by native_decide
theorem chunk_114 : replay 100 checkpoints[114]! = checkpoints[115]! := by native_decide
theorem chunk_115 : replay 100 checkpoints[115]! = checkpoints[116]! := by native_decide
theorem chunk_116 : replay 100 checkpoints[116]! = checkpoints[117]! := by native_decide
theorem chunk_117 : replay 100 checkpoints[117]! = checkpoints[118]! := by native_decide
theorem chunk_118 : replay 100 checkpoints[118]! = checkpoints[119]! := by native_decide
theorem chunk_119 : replay 100 checkpoints[119]! = checkpoints[120]! := by native_decide
theorem chunk_120 : replay 100 checkpoints[120]! = checkpoints[121]! := by native_decide
theorem chunk_121 : replay 100 checkpoints[121]! = checkpoints[122]! := by native_decide
theorem chunk_122 : replay 100 checkpoints[122]! = checkpoints[123]! := by native_decide
theorem chunk_123 : replay 100 checkpoints[123]! = checkpoints[124]! := by native_decide
theorem chunk_124 : replay 100 checkpoints[124]! = checkpoints[125]! := by native_decide
theorem chunk_125 : replay 100 checkpoints[125]! = checkpoints[126]! := by native_decide
theorem chunk_126 : replay 100 checkpoints[126]! = checkpoints[127]! := by native_decide
theorem chunk_127 : replay 100 checkpoints[127]! = checkpoints[128]! := by native_decide
theorem chunk_128 : replay 100 checkpoints[128]! = checkpoints[129]! := by native_decide
theorem chunk_129 : replay 100 checkpoints[129]! = checkpoints[130]! := by native_decide
theorem chunk_130 : replay 100 checkpoints[130]! = checkpoints[131]! := by native_decide
theorem chunk_131 : replay 100 checkpoints[131]! = checkpoints[132]! := by native_decide
theorem chunk_132 : replay 100 checkpoints[132]! = checkpoints[133]! := by native_decide
theorem chunk_133 : replay 100 checkpoints[133]! = checkpoints[134]! := by native_decide
theorem chunk_134 : replay 100 checkpoints[134]! = checkpoints[135]! := by native_decide
theorem chunk_135 : replay 100 checkpoints[135]! = checkpoints[136]! := by native_decide
theorem chunk_136 : replay 100 checkpoints[136]! = checkpoints[137]! := by native_decide
theorem chunk_137 : replay 100 checkpoints[137]! = checkpoints[138]! := by native_decide
theorem chunk_138 : replay 100 checkpoints[138]! = checkpoints[139]! := by native_decide
theorem chunk_139 : replay 100 checkpoints[139]! = checkpoints[140]! := by native_decide
theorem chunk_140 : replay 100 checkpoints[140]! = checkpoints[141]! := by native_decide
theorem chunk_141 : replay 100 checkpoints[141]! = checkpoints[142]! := by native_decide
theorem chunk_142 : replay 100 checkpoints[142]! = checkpoints[143]! := by native_decide
theorem chunk_143 : replay 100 checkpoints[143]! = checkpoints[144]! := by native_decide
theorem chunk_144 : replay 100 checkpoints[144]! = checkpoints[145]! := by native_decide
theorem chunk_145 : replay 100 checkpoints[145]! = checkpoints[146]! := by native_decide
theorem chunk_146 : replay 100 checkpoints[146]! = checkpoints[147]! := by native_decide
theorem chunk_147 : replay 100 checkpoints[147]! = checkpoints[148]! := by native_decide
theorem chunk_148 : replay 100 checkpoints[148]! = checkpoints[149]! := by native_decide
theorem chunk_149 : replay 100 checkpoints[149]! = checkpoints[150]! := by native_decide
theorem chunk_150 : replay 100 checkpoints[150]! = checkpoints[151]! := by native_decide
theorem chunk_151 : replay 100 checkpoints[151]! = checkpoints[152]! := by native_decide
theorem chunk_152 : replay 100 checkpoints[152]! = checkpoints[153]! := by native_decide
theorem chunk_153 : replay 100 checkpoints[153]! = checkpoints[154]! := by native_decide
theorem chunk_154 : replay 100 checkpoints[154]! = checkpoints[155]! := by native_decide
theorem chunk_155 : replay 100 checkpoints[155]! = checkpoints[156]! := by native_decide
theorem chunk_156 : replay 100 checkpoints[156]! = checkpoints[157]! := by native_decide
theorem chunk_157 : replay 100 checkpoints[157]! = checkpoints[158]! := by native_decide
theorem chunk_158 : replay 100 checkpoints[158]! = checkpoints[159]! := by native_decide
theorem chunk_159 : replay 40 checkpoints[159]! = checkpoints[160]! := by native_decide
theorem chunk_160 : replay 38 checkpoints[160]! = checkpoints[161]! := by native_decide

theorem cumulative_0 : replay 0 blank = checkpoints[0]! := by decide
theorem cumulative_1 : replay 100 blank = checkpoints[1]! := by
  rw [show 100 = 0+100 by omega, replay_add, cumulative_0, chunk_0]
theorem cumulative_2 : replay 200 blank = checkpoints[2]! := by
  rw [show 200 = 100+100 by omega, replay_add, cumulative_1, chunk_1]
theorem cumulative_3 : replay 300 blank = checkpoints[3]! := by
  rw [show 300 = 200+100 by omega, replay_add, cumulative_2, chunk_2]
theorem cumulative_4 : replay 400 blank = checkpoints[4]! := by
  rw [show 400 = 300+100 by omega, replay_add, cumulative_3, chunk_3]
theorem cumulative_5 : replay 500 blank = checkpoints[5]! := by
  rw [show 500 = 400+100 by omega, replay_add, cumulative_4, chunk_4]
theorem cumulative_6 : replay 600 blank = checkpoints[6]! := by
  rw [show 600 = 500+100 by omega, replay_add, cumulative_5, chunk_5]
theorem cumulative_7 : replay 700 blank = checkpoints[7]! := by
  rw [show 700 = 600+100 by omega, replay_add, cumulative_6, chunk_6]
theorem cumulative_8 : replay 800 blank = checkpoints[8]! := by
  rw [show 800 = 700+100 by omega, replay_add, cumulative_7, chunk_7]
theorem cumulative_9 : replay 900 blank = checkpoints[9]! := by
  rw [show 900 = 800+100 by omega, replay_add, cumulative_8, chunk_8]
theorem cumulative_10 : replay 1000 blank = checkpoints[10]! := by
  rw [show 1000 = 900+100 by omega, replay_add, cumulative_9, chunk_9]
theorem cumulative_11 : replay 1100 blank = checkpoints[11]! := by
  rw [show 1100 = 1000+100 by omega, replay_add, cumulative_10, chunk_10]
theorem cumulative_12 : replay 1200 blank = checkpoints[12]! := by
  rw [show 1200 = 1100+100 by omega, replay_add, cumulative_11, chunk_11]
theorem cumulative_13 : replay 1300 blank = checkpoints[13]! := by
  rw [show 1300 = 1200+100 by omega, replay_add, cumulative_12, chunk_12]
theorem cumulative_14 : replay 1400 blank = checkpoints[14]! := by
  rw [show 1400 = 1300+100 by omega, replay_add, cumulative_13, chunk_13]
theorem cumulative_15 : replay 1500 blank = checkpoints[15]! := by
  rw [show 1500 = 1400+100 by omega, replay_add, cumulative_14, chunk_14]
theorem cumulative_16 : replay 1600 blank = checkpoints[16]! := by
  rw [show 1600 = 1500+100 by omega, replay_add, cumulative_15, chunk_15]
theorem cumulative_17 : replay 1700 blank = checkpoints[17]! := by
  rw [show 1700 = 1600+100 by omega, replay_add, cumulative_16, chunk_16]
theorem cumulative_18 : replay 1800 blank = checkpoints[18]! := by
  rw [show 1800 = 1700+100 by omega, replay_add, cumulative_17, chunk_17]
theorem cumulative_19 : replay 1900 blank = checkpoints[19]! := by
  rw [show 1900 = 1800+100 by omega, replay_add, cumulative_18, chunk_18]
theorem cumulative_20 : replay 2000 blank = checkpoints[20]! := by
  rw [show 2000 = 1900+100 by omega, replay_add, cumulative_19, chunk_19]
theorem cumulative_21 : replay 2100 blank = checkpoints[21]! := by
  rw [show 2100 = 2000+100 by omega, replay_add, cumulative_20, chunk_20]
theorem cumulative_22 : replay 2200 blank = checkpoints[22]! := by
  rw [show 2200 = 2100+100 by omega, replay_add, cumulative_21, chunk_21]
theorem cumulative_23 : replay 2300 blank = checkpoints[23]! := by
  rw [show 2300 = 2200+100 by omega, replay_add, cumulative_22, chunk_22]
theorem cumulative_24 : replay 2400 blank = checkpoints[24]! := by
  rw [show 2400 = 2300+100 by omega, replay_add, cumulative_23, chunk_23]
theorem cumulative_25 : replay 2500 blank = checkpoints[25]! := by
  rw [show 2500 = 2400+100 by omega, replay_add, cumulative_24, chunk_24]
theorem cumulative_26 : replay 2600 blank = checkpoints[26]! := by
  rw [show 2600 = 2500+100 by omega, replay_add, cumulative_25, chunk_25]
theorem cumulative_27 : replay 2700 blank = checkpoints[27]! := by
  rw [show 2700 = 2600+100 by omega, replay_add, cumulative_26, chunk_26]
theorem cumulative_28 : replay 2800 blank = checkpoints[28]! := by
  rw [show 2800 = 2700+100 by omega, replay_add, cumulative_27, chunk_27]
theorem cumulative_29 : replay 2900 blank = checkpoints[29]! := by
  rw [show 2900 = 2800+100 by omega, replay_add, cumulative_28, chunk_28]
theorem cumulative_30 : replay 3000 blank = checkpoints[30]! := by
  rw [show 3000 = 2900+100 by omega, replay_add, cumulative_29, chunk_29]
theorem cumulative_31 : replay 3100 blank = checkpoints[31]! := by
  rw [show 3100 = 3000+100 by omega, replay_add, cumulative_30, chunk_30]
theorem cumulative_32 : replay 3200 blank = checkpoints[32]! := by
  rw [show 3200 = 3100+100 by omega, replay_add, cumulative_31, chunk_31]
theorem cumulative_33 : replay 3300 blank = checkpoints[33]! := by
  rw [show 3300 = 3200+100 by omega, replay_add, cumulative_32, chunk_32]
theorem cumulative_34 : replay 3400 blank = checkpoints[34]! := by
  rw [show 3400 = 3300+100 by omega, replay_add, cumulative_33, chunk_33]
theorem cumulative_35 : replay 3500 blank = checkpoints[35]! := by
  rw [show 3500 = 3400+100 by omega, replay_add, cumulative_34, chunk_34]
theorem cumulative_36 : replay 3600 blank = checkpoints[36]! := by
  rw [show 3600 = 3500+100 by omega, replay_add, cumulative_35, chunk_35]
theorem cumulative_37 : replay 3700 blank = checkpoints[37]! := by
  rw [show 3700 = 3600+100 by omega, replay_add, cumulative_36, chunk_36]
theorem cumulative_38 : replay 3800 blank = checkpoints[38]! := by
  rw [show 3800 = 3700+100 by omega, replay_add, cumulative_37, chunk_37]
theorem cumulative_39 : replay 3900 blank = checkpoints[39]! := by
  rw [show 3900 = 3800+100 by omega, replay_add, cumulative_38, chunk_38]
theorem cumulative_40 : replay 4000 blank = checkpoints[40]! := by
  rw [show 4000 = 3900+100 by omega, replay_add, cumulative_39, chunk_39]
theorem cumulative_41 : replay 4100 blank = checkpoints[41]! := by
  rw [show 4100 = 4000+100 by omega, replay_add, cumulative_40, chunk_40]
theorem cumulative_42 : replay 4200 blank = checkpoints[42]! := by
  rw [show 4200 = 4100+100 by omega, replay_add, cumulative_41, chunk_41]
theorem cumulative_43 : replay 4300 blank = checkpoints[43]! := by
  rw [show 4300 = 4200+100 by omega, replay_add, cumulative_42, chunk_42]
theorem cumulative_44 : replay 4400 blank = checkpoints[44]! := by
  rw [show 4400 = 4300+100 by omega, replay_add, cumulative_43, chunk_43]
theorem cumulative_45 : replay 4500 blank = checkpoints[45]! := by
  rw [show 4500 = 4400+100 by omega, replay_add, cumulative_44, chunk_44]
theorem cumulative_46 : replay 4600 blank = checkpoints[46]! := by
  rw [show 4600 = 4500+100 by omega, replay_add, cumulative_45, chunk_45]
theorem cumulative_47 : replay 4700 blank = checkpoints[47]! := by
  rw [show 4700 = 4600+100 by omega, replay_add, cumulative_46, chunk_46]
theorem cumulative_48 : replay 4800 blank = checkpoints[48]! := by
  rw [show 4800 = 4700+100 by omega, replay_add, cumulative_47, chunk_47]
theorem cumulative_49 : replay 4900 blank = checkpoints[49]! := by
  rw [show 4900 = 4800+100 by omega, replay_add, cumulative_48, chunk_48]
theorem cumulative_50 : replay 5000 blank = checkpoints[50]! := by
  rw [show 5000 = 4900+100 by omega, replay_add, cumulative_49, chunk_49]
theorem cumulative_51 : replay 5100 blank = checkpoints[51]! := by
  rw [show 5100 = 5000+100 by omega, replay_add, cumulative_50, chunk_50]
theorem cumulative_52 : replay 5200 blank = checkpoints[52]! := by
  rw [show 5200 = 5100+100 by omega, replay_add, cumulative_51, chunk_51]
theorem cumulative_53 : replay 5300 blank = checkpoints[53]! := by
  rw [show 5300 = 5200+100 by omega, replay_add, cumulative_52, chunk_52]
theorem cumulative_54 : replay 5400 blank = checkpoints[54]! := by
  rw [show 5400 = 5300+100 by omega, replay_add, cumulative_53, chunk_53]
theorem cumulative_55 : replay 5500 blank = checkpoints[55]! := by
  rw [show 5500 = 5400+100 by omega, replay_add, cumulative_54, chunk_54]
theorem cumulative_56 : replay 5600 blank = checkpoints[56]! := by
  rw [show 5600 = 5500+100 by omega, replay_add, cumulative_55, chunk_55]
theorem cumulative_57 : replay 5700 blank = checkpoints[57]! := by
  rw [show 5700 = 5600+100 by omega, replay_add, cumulative_56, chunk_56]
theorem cumulative_58 : replay 5800 blank = checkpoints[58]! := by
  rw [show 5800 = 5700+100 by omega, replay_add, cumulative_57, chunk_57]
theorem cumulative_59 : replay 5900 blank = checkpoints[59]! := by
  rw [show 5900 = 5800+100 by omega, replay_add, cumulative_58, chunk_58]
theorem cumulative_60 : replay 6000 blank = checkpoints[60]! := by
  rw [show 6000 = 5900+100 by omega, replay_add, cumulative_59, chunk_59]
theorem cumulative_61 : replay 6100 blank = checkpoints[61]! := by
  rw [show 6100 = 6000+100 by omega, replay_add, cumulative_60, chunk_60]
theorem cumulative_62 : replay 6200 blank = checkpoints[62]! := by
  rw [show 6200 = 6100+100 by omega, replay_add, cumulative_61, chunk_61]
theorem cumulative_63 : replay 6300 blank = checkpoints[63]! := by
  rw [show 6300 = 6200+100 by omega, replay_add, cumulative_62, chunk_62]
theorem cumulative_64 : replay 6400 blank = checkpoints[64]! := by
  rw [show 6400 = 6300+100 by omega, replay_add, cumulative_63, chunk_63]
theorem cumulative_65 : replay 6500 blank = checkpoints[65]! := by
  rw [show 6500 = 6400+100 by omega, replay_add, cumulative_64, chunk_64]
theorem cumulative_66 : replay 6600 blank = checkpoints[66]! := by
  rw [show 6600 = 6500+100 by omega, replay_add, cumulative_65, chunk_65]
theorem cumulative_67 : replay 6700 blank = checkpoints[67]! := by
  rw [show 6700 = 6600+100 by omega, replay_add, cumulative_66, chunk_66]
theorem cumulative_68 : replay 6800 blank = checkpoints[68]! := by
  rw [show 6800 = 6700+100 by omega, replay_add, cumulative_67, chunk_67]
theorem cumulative_69 : replay 6900 blank = checkpoints[69]! := by
  rw [show 6900 = 6800+100 by omega, replay_add, cumulative_68, chunk_68]
theorem cumulative_70 : replay 7000 blank = checkpoints[70]! := by
  rw [show 7000 = 6900+100 by omega, replay_add, cumulative_69, chunk_69]
theorem cumulative_71 : replay 7100 blank = checkpoints[71]! := by
  rw [show 7100 = 7000+100 by omega, replay_add, cumulative_70, chunk_70]
theorem cumulative_72 : replay 7200 blank = checkpoints[72]! := by
  rw [show 7200 = 7100+100 by omega, replay_add, cumulative_71, chunk_71]
theorem cumulative_73 : replay 7300 blank = checkpoints[73]! := by
  rw [show 7300 = 7200+100 by omega, replay_add, cumulative_72, chunk_72]
theorem cumulative_74 : replay 7400 blank = checkpoints[74]! := by
  rw [show 7400 = 7300+100 by omega, replay_add, cumulative_73, chunk_73]
theorem cumulative_75 : replay 7500 blank = checkpoints[75]! := by
  rw [show 7500 = 7400+100 by omega, replay_add, cumulative_74, chunk_74]
theorem cumulative_76 : replay 7600 blank = checkpoints[76]! := by
  rw [show 7600 = 7500+100 by omega, replay_add, cumulative_75, chunk_75]
theorem cumulative_77 : replay 7700 blank = checkpoints[77]! := by
  rw [show 7700 = 7600+100 by omega, replay_add, cumulative_76, chunk_76]
theorem cumulative_78 : replay 7800 blank = checkpoints[78]! := by
  rw [show 7800 = 7700+100 by omega, replay_add, cumulative_77, chunk_77]
theorem cumulative_79 : replay 7900 blank = checkpoints[79]! := by
  rw [show 7900 = 7800+100 by omega, replay_add, cumulative_78, chunk_78]
theorem cumulative_80 : replay 8000 blank = checkpoints[80]! := by
  rw [show 8000 = 7900+100 by omega, replay_add, cumulative_79, chunk_79]
theorem cumulative_81 : replay 8100 blank = checkpoints[81]! := by
  rw [show 8100 = 8000+100 by omega, replay_add, cumulative_80, chunk_80]
theorem cumulative_82 : replay 8200 blank = checkpoints[82]! := by
  rw [show 8200 = 8100+100 by omega, replay_add, cumulative_81, chunk_81]
theorem cumulative_83 : replay 8300 blank = checkpoints[83]! := by
  rw [show 8300 = 8200+100 by omega, replay_add, cumulative_82, chunk_82]
theorem cumulative_84 : replay 8400 blank = checkpoints[84]! := by
  rw [show 8400 = 8300+100 by omega, replay_add, cumulative_83, chunk_83]
theorem cumulative_85 : replay 8500 blank = checkpoints[85]! := by
  rw [show 8500 = 8400+100 by omega, replay_add, cumulative_84, chunk_84]
theorem cumulative_86 : replay 8600 blank = checkpoints[86]! := by
  rw [show 8600 = 8500+100 by omega, replay_add, cumulative_85, chunk_85]
theorem cumulative_87 : replay 8700 blank = checkpoints[87]! := by
  rw [show 8700 = 8600+100 by omega, replay_add, cumulative_86, chunk_86]
theorem cumulative_88 : replay 8800 blank = checkpoints[88]! := by
  rw [show 8800 = 8700+100 by omega, replay_add, cumulative_87, chunk_87]
theorem cumulative_89 : replay 8900 blank = checkpoints[89]! := by
  rw [show 8900 = 8800+100 by omega, replay_add, cumulative_88, chunk_88]
theorem cumulative_90 : replay 9000 blank = checkpoints[90]! := by
  rw [show 9000 = 8900+100 by omega, replay_add, cumulative_89, chunk_89]
theorem cumulative_91 : replay 9100 blank = checkpoints[91]! := by
  rw [show 9100 = 9000+100 by omega, replay_add, cumulative_90, chunk_90]
theorem cumulative_92 : replay 9200 blank = checkpoints[92]! := by
  rw [show 9200 = 9100+100 by omega, replay_add, cumulative_91, chunk_91]
theorem cumulative_93 : replay 9300 blank = checkpoints[93]! := by
  rw [show 9300 = 9200+100 by omega, replay_add, cumulative_92, chunk_92]
theorem cumulative_94 : replay 9400 blank = checkpoints[94]! := by
  rw [show 9400 = 9300+100 by omega, replay_add, cumulative_93, chunk_93]
theorem cumulative_95 : replay 9500 blank = checkpoints[95]! := by
  rw [show 9500 = 9400+100 by omega, replay_add, cumulative_94, chunk_94]
theorem cumulative_96 : replay 9600 blank = checkpoints[96]! := by
  rw [show 9600 = 9500+100 by omega, replay_add, cumulative_95, chunk_95]
theorem cumulative_97 : replay 9700 blank = checkpoints[97]! := by
  rw [show 9700 = 9600+100 by omega, replay_add, cumulative_96, chunk_96]
theorem cumulative_98 : replay 9800 blank = checkpoints[98]! := by
  rw [show 9800 = 9700+100 by omega, replay_add, cumulative_97, chunk_97]
theorem cumulative_99 : replay 9900 blank = checkpoints[99]! := by
  rw [show 9900 = 9800+100 by omega, replay_add, cumulative_98, chunk_98]
theorem cumulative_100 : replay 10000 blank = checkpoints[100]! := by
  rw [show 10000 = 9900+100 by omega, replay_add, cumulative_99, chunk_99]
theorem cumulative_101 : replay 10100 blank = checkpoints[101]! := by
  rw [show 10100 = 10000+100 by omega, replay_add, cumulative_100, chunk_100]
theorem cumulative_102 : replay 10200 blank = checkpoints[102]! := by
  rw [show 10200 = 10100+100 by omega, replay_add, cumulative_101, chunk_101]
theorem cumulative_103 : replay 10300 blank = checkpoints[103]! := by
  rw [show 10300 = 10200+100 by omega, replay_add, cumulative_102, chunk_102]
theorem cumulative_104 : replay 10400 blank = checkpoints[104]! := by
  rw [show 10400 = 10300+100 by omega, replay_add, cumulative_103, chunk_103]
theorem cumulative_105 : replay 10500 blank = checkpoints[105]! := by
  rw [show 10500 = 10400+100 by omega, replay_add, cumulative_104, chunk_104]
theorem cumulative_106 : replay 10600 blank = checkpoints[106]! := by
  rw [show 10600 = 10500+100 by omega, replay_add, cumulative_105, chunk_105]
theorem cumulative_107 : replay 10700 blank = checkpoints[107]! := by
  rw [show 10700 = 10600+100 by omega, replay_add, cumulative_106, chunk_106]
theorem cumulative_108 : replay 10800 blank = checkpoints[108]! := by
  rw [show 10800 = 10700+100 by omega, replay_add, cumulative_107, chunk_107]
theorem cumulative_109 : replay 10900 blank = checkpoints[109]! := by
  rw [show 10900 = 10800+100 by omega, replay_add, cumulative_108, chunk_108]
theorem cumulative_110 : replay 11000 blank = checkpoints[110]! := by
  rw [show 11000 = 10900+100 by omega, replay_add, cumulative_109, chunk_109]
theorem cumulative_111 : replay 11100 blank = checkpoints[111]! := by
  rw [show 11100 = 11000+100 by omega, replay_add, cumulative_110, chunk_110]
theorem cumulative_112 : replay 11200 blank = checkpoints[112]! := by
  rw [show 11200 = 11100+100 by omega, replay_add, cumulative_111, chunk_111]
theorem cumulative_113 : replay 11300 blank = checkpoints[113]! := by
  rw [show 11300 = 11200+100 by omega, replay_add, cumulative_112, chunk_112]
theorem cumulative_114 : replay 11400 blank = checkpoints[114]! := by
  rw [show 11400 = 11300+100 by omega, replay_add, cumulative_113, chunk_113]
theorem cumulative_115 : replay 11500 blank = checkpoints[115]! := by
  rw [show 11500 = 11400+100 by omega, replay_add, cumulative_114, chunk_114]
theorem cumulative_116 : replay 11600 blank = checkpoints[116]! := by
  rw [show 11600 = 11500+100 by omega, replay_add, cumulative_115, chunk_115]
theorem cumulative_117 : replay 11700 blank = checkpoints[117]! := by
  rw [show 11700 = 11600+100 by omega, replay_add, cumulative_116, chunk_116]
theorem cumulative_118 : replay 11800 blank = checkpoints[118]! := by
  rw [show 11800 = 11700+100 by omega, replay_add, cumulative_117, chunk_117]
theorem cumulative_119 : replay 11900 blank = checkpoints[119]! := by
  rw [show 11900 = 11800+100 by omega, replay_add, cumulative_118, chunk_118]
theorem cumulative_120 : replay 12000 blank = checkpoints[120]! := by
  rw [show 12000 = 11900+100 by omega, replay_add, cumulative_119, chunk_119]
theorem cumulative_121 : replay 12100 blank = checkpoints[121]! := by
  rw [show 12100 = 12000+100 by omega, replay_add, cumulative_120, chunk_120]
theorem cumulative_122 : replay 12200 blank = checkpoints[122]! := by
  rw [show 12200 = 12100+100 by omega, replay_add, cumulative_121, chunk_121]
theorem cumulative_123 : replay 12300 blank = checkpoints[123]! := by
  rw [show 12300 = 12200+100 by omega, replay_add, cumulative_122, chunk_122]
theorem cumulative_124 : replay 12400 blank = checkpoints[124]! := by
  rw [show 12400 = 12300+100 by omega, replay_add, cumulative_123, chunk_123]
theorem cumulative_125 : replay 12500 blank = checkpoints[125]! := by
  rw [show 12500 = 12400+100 by omega, replay_add, cumulative_124, chunk_124]
theorem cumulative_126 : replay 12600 blank = checkpoints[126]! := by
  rw [show 12600 = 12500+100 by omega, replay_add, cumulative_125, chunk_125]
theorem cumulative_127 : replay 12700 blank = checkpoints[127]! := by
  rw [show 12700 = 12600+100 by omega, replay_add, cumulative_126, chunk_126]
theorem cumulative_128 : replay 12800 blank = checkpoints[128]! := by
  rw [show 12800 = 12700+100 by omega, replay_add, cumulative_127, chunk_127]
theorem cumulative_129 : replay 12900 blank = checkpoints[129]! := by
  rw [show 12900 = 12800+100 by omega, replay_add, cumulative_128, chunk_128]
theorem cumulative_130 : replay 13000 blank = checkpoints[130]! := by
  rw [show 13000 = 12900+100 by omega, replay_add, cumulative_129, chunk_129]
theorem cumulative_131 : replay 13100 blank = checkpoints[131]! := by
  rw [show 13100 = 13000+100 by omega, replay_add, cumulative_130, chunk_130]
theorem cumulative_132 : replay 13200 blank = checkpoints[132]! := by
  rw [show 13200 = 13100+100 by omega, replay_add, cumulative_131, chunk_131]
theorem cumulative_133 : replay 13300 blank = checkpoints[133]! := by
  rw [show 13300 = 13200+100 by omega, replay_add, cumulative_132, chunk_132]
theorem cumulative_134 : replay 13400 blank = checkpoints[134]! := by
  rw [show 13400 = 13300+100 by omega, replay_add, cumulative_133, chunk_133]
theorem cumulative_135 : replay 13500 blank = checkpoints[135]! := by
  rw [show 13500 = 13400+100 by omega, replay_add, cumulative_134, chunk_134]
theorem cumulative_136 : replay 13600 blank = checkpoints[136]! := by
  rw [show 13600 = 13500+100 by omega, replay_add, cumulative_135, chunk_135]
theorem cumulative_137 : replay 13700 blank = checkpoints[137]! := by
  rw [show 13700 = 13600+100 by omega, replay_add, cumulative_136, chunk_136]
theorem cumulative_138 : replay 13800 blank = checkpoints[138]! := by
  rw [show 13800 = 13700+100 by omega, replay_add, cumulative_137, chunk_137]
theorem cumulative_139 : replay 13900 blank = checkpoints[139]! := by
  rw [show 13900 = 13800+100 by omega, replay_add, cumulative_138, chunk_138]
theorem cumulative_140 : replay 14000 blank = checkpoints[140]! := by
  rw [show 14000 = 13900+100 by omega, replay_add, cumulative_139, chunk_139]
theorem cumulative_141 : replay 14100 blank = checkpoints[141]! := by
  rw [show 14100 = 14000+100 by omega, replay_add, cumulative_140, chunk_140]
theorem cumulative_142 : replay 14200 blank = checkpoints[142]! := by
  rw [show 14200 = 14100+100 by omega, replay_add, cumulative_141, chunk_141]
theorem cumulative_143 : replay 14300 blank = checkpoints[143]! := by
  rw [show 14300 = 14200+100 by omega, replay_add, cumulative_142, chunk_142]
theorem cumulative_144 : replay 14400 blank = checkpoints[144]! := by
  rw [show 14400 = 14300+100 by omega, replay_add, cumulative_143, chunk_143]
theorem cumulative_145 : replay 14500 blank = checkpoints[145]! := by
  rw [show 14500 = 14400+100 by omega, replay_add, cumulative_144, chunk_144]
theorem cumulative_146 : replay 14600 blank = checkpoints[146]! := by
  rw [show 14600 = 14500+100 by omega, replay_add, cumulative_145, chunk_145]
theorem cumulative_147 : replay 14700 blank = checkpoints[147]! := by
  rw [show 14700 = 14600+100 by omega, replay_add, cumulative_146, chunk_146]
theorem cumulative_148 : replay 14800 blank = checkpoints[148]! := by
  rw [show 14800 = 14700+100 by omega, replay_add, cumulative_147, chunk_147]
theorem cumulative_149 : replay 14900 blank = checkpoints[149]! := by
  rw [show 14900 = 14800+100 by omega, replay_add, cumulative_148, chunk_148]
theorem cumulative_150 : replay 15000 blank = checkpoints[150]! := by
  rw [show 15000 = 14900+100 by omega, replay_add, cumulative_149, chunk_149]
theorem cumulative_151 : replay 15100 blank = checkpoints[151]! := by
  rw [show 15100 = 15000+100 by omega, replay_add, cumulative_150, chunk_150]
theorem cumulative_152 : replay 15200 blank = checkpoints[152]! := by
  rw [show 15200 = 15100+100 by omega, replay_add, cumulative_151, chunk_151]
theorem cumulative_153 : replay 15300 blank = checkpoints[153]! := by
  rw [show 15300 = 15200+100 by omega, replay_add, cumulative_152, chunk_152]
theorem cumulative_154 : replay 15400 blank = checkpoints[154]! := by
  rw [show 15400 = 15300+100 by omega, replay_add, cumulative_153, chunk_153]
theorem cumulative_155 : replay 15500 blank = checkpoints[155]! := by
  rw [show 15500 = 15400+100 by omega, replay_add, cumulative_154, chunk_154]
theorem cumulative_156 : replay 15600 blank = checkpoints[156]! := by
  rw [show 15600 = 15500+100 by omega, replay_add, cumulative_155, chunk_155]
theorem cumulative_157 : replay 15700 blank = checkpoints[157]! := by
  rw [show 15700 = 15600+100 by omega, replay_add, cumulative_156, chunk_156]
theorem cumulative_158 : replay 15800 blank = checkpoints[158]! := by
  rw [show 15800 = 15700+100 by omega, replay_add, cumulative_157, chunk_157]
theorem cumulative_159 : replay 15900 blank = checkpoints[159]! := by
  rw [show 15900 = 15800+100 by omega, replay_add, cumulative_158, chunk_158]
theorem blank_replay : replay 15940 blank = checkpoints[160]! := by
  rw [show 15940 = 15900+40 by omega, replay_add, cumulative_159, chunk_159]

theorem handoff_replay : replay 15978 blank = checkpoints[161]! := by
  rw [show 15978 = 15940+38 by omega, replay_add, blank_replay, chunk_160]
/-- The exact blank-tape PC22 configuration: q=156 is compacted source PC22,
    the head is at absolute coordinate -22, and both finite sides encode all
    nonblank tape cells (cells beyond them are blank). -/
def pc22Exact : Config :=
  ⟨156, -22, 103162235640599950001176575, 4137724⟩

theorem checkpoint_15940_is_pc22 : checkpoints[160]! = pc22Exact := by native_decide

theorem blank_replay_pc22 : replay 15940 blank = pc22Exact := by
  rw [blank_replay, checkpoint_15940_is_pc22]

/-- On the left tape, bit 0 is the cell immediately left of the head. The
    register blocks begin at bit 68: a value n is encoded as n+1 consecutive
    ones. Thus `111 0 1 0 ... 1` decodes to `[2,0,0,0,0,0,0,0,0]`. -/
def pc22RegisterBlock : List Bool :=
  (List.range 20).map (fun i => i < 3 || (i < 19 && i % 2 == 0))

def pc22RegisterValues : List Nat := [2, 0, 0, 0, 0, 0, 0, 0, 0]

def encodeUnaryRegisters : List Nat → List Bool
  | [] => []
  | n :: rest => List.replicate (n+1) true ++ false :: encodeUnaryRegisters rest

theorem pc22_register_values :
    pc22RegisterBlock = encodeUnaryRegisters pc22RegisterValues := by native_decide

theorem pc22_register_block :
    (List.range 20).all (fun i => Nat.testBit pc22Exact.left (68+i) ==
      (i < 3 || (i < 19 && i % 2 == 0))) = true := by native_decide

theorem pc22_padding_block :
    (List.range 28).all (fun i => Nat.testBit pc22Exact.left (38+i)) = true := by
  native_decide

theorem pc22_gate_block :
    Nat.testBit pc22Exact.left 66 = false ∧ Nat.testBit pc22Exact.left 67 = false := by
  native_decide

/-- The selector never reaches the halt row during the blank replay. This
    makes every table lookup in the replay a lookup in one of the 191 literal
    working-state rows, rather than a default array value. -/
def traceInRange : Nat → Config → Bool
  | 0, c => c.q < 191
  | n+1, c => c.q < 191 && traceInRange n (machineStep c)

theorem blank_startup_controls_in_range : traceInRange 15940 blank = true := by
  native_decide

theorem blank_handoff_controls_in_range : traceInRange 15978 blank = true := by
  native_decide

/-- The 47-cell source window spans cells -60 through -14, with the head at
    offset 38. Its literal bits are `1^38 ++ 00 ++ 1111110`. -/
def pc22WindowBits : List Bool :=
  List.replicate 38 true ++ [false, false, true, true, true, true, true, true, false]

theorem pc22_window_bits : pc22WindowBits.length = 47 := by native_decide

theorem pc22_window_literal :
    (List.range 47).all (fun i =>
      (if i < 38 then Nat.testBit pc22Exact.left (37-i)
       else Nat.testBit pc22Exact.rightTape (i-38)) == pc22WindowBits[i]!) = true := by
  native_decide

end ZF191Startup191
