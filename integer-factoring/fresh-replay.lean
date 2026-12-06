/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import LeanChecker

unsafe def directReplay : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  IO.println "Starting direct fresh transitive kernel replay"
  replayFromFresh `Submission
  IO.println "Direct fresh transitive kernel replay passed"

set_option maxHeartbeats 0 in
#eval directReplay
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
