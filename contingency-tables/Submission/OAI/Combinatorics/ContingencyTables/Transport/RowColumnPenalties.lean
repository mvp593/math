-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Transport.NestedPenaltyApplication
import Submission.OAI.Combinatorics.ContingencyTables.Model
import Submission.ContingencyTablesStatement

namespace OAI

/-!
# Literal doubled row and column penalties

The false coordinate of a cell is its row value x. Its true coordinate
is y, with physical column value q=B-y. Thus row and column factor groups
are disjoint, while their small-cell subsets are nested inside them.
Offsets below are the actual full margins and capacity sums of the paper.
-/

namespace ContingencyTables.RowColumnPenalties

open scoped BigOperators Classical Matrix
open CommonBasesFPRAS ProductIntegerSignature NestedProductSignature
open NestedPenaltyApplication BalancedBox

variable {I J : Type*} [Fintype I] [Fintype J]





















end ContingencyTables.RowColumnPenalties

end OAI
