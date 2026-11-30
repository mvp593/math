import LeanChecker

unsafe def directReplay : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  IO.println "Starting direct fresh transitive kernel replay"
  replayFromFresh `Submission
  IO.println "Direct fresh transitive kernel replay passed"

set_option maxHeartbeats 0 in
#eval directReplay
