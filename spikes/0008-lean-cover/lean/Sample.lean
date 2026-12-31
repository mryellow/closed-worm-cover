module
public import Data

@[expose] public section
open Cover.Leaf
set_option profiler true
set_option maxRecDepth 100000
theorem ok : checkAll 60 sample = true := by decide +kernel
#print axioms ok
