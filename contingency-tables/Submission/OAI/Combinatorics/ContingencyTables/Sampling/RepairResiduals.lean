-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.RepairPrefixes
import Submission.OAI.Combinatorics.ContingencyTables.Transport.CompletionCounts
import Submission.ContingencyTablesStatement

namespace OAI

/-! # Original residual bounds are preserved by the literal repair

Only a small source entry is lowered. Every large entry is unchanged or
increased. Since full row and column-view totals are preserved, the
small row/column sums cannot increase.
-/

namespace ContingencyTables

open scoped BigOperators Classical
open PaddedCompletions CompletionCounts

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]











end ContingencyTables

end OAI
