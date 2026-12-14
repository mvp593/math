-- Repacked for the Big O Speedrun verifier (Submission layout, issue #321); see README.md.
import Submission.OAI.Combinatorics.ContingencyTables.Transport.RowColumnPenalties
import Submission.ContingencyTablesStatement

namespace OAI

/-!
# Zero penalties are exactly padded residual completions

Retain the small x,y views and fill every large cell with the balanced
pair (A,B-A). For an assignment supported on large cells, the full margin
equations are precisely the padded residual margin equations. The small
positive-part penalties enforce the original nonnegative residual tests.
-/

namespace ContingencyTables.PaddedCompletions

open scoped BigOperators Classical
open RowColumnPenalties NestedPenaltyApplication BalancedBox

variable {I J : Type*} [Fintype I] [Fintype J]














end ContingencyTables.PaddedCompletions

end OAI
