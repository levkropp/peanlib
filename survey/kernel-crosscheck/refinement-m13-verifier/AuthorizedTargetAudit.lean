import AuthorizedTarget
import Replay
open PAData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem authorized_source_exact :
    expectedTarget = some Replay.target := by decide
#print axioms authorized_source_exact