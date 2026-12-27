import P71
open P71 Finset

-- Position sets keep both reflected possibilities.
example : ({(1,3)} : Edges) ∈ choices 5 4 3 := by decide
example : ({(3,5)} : Edges) ∈ choices 5 4 3 := by decide
example : ({(2,4)} : Edges) ∉ choices 5 4 3 := by decide
-- A card-only test would have accepted the isolated midpoint.
example : ({(2,4)} : Edges) ∈ (layer 5 3).powersetCard (quota 5 4 3) := by decide
-- Taking both incident edges is a single valid decision.
example : ({(1,3),(3,5)} : Edges) ∈ choices 5 5 3 := by decide
example : ({(1,3),(2,4)} : Edges) ∈ choices 5 5 3 := by decide
example : ({(3,5),(2,4)} : Edges) ∈ choices 5 5 3 := by decide
example : (choices 5 5 3).card = 3 := by decide
-- A single replacement loses a vertex while preserving total length.
example : ({(1,4),(3,6)} : Edges) ∈ choices 6 5 3 := by decide
example : ({(1,4),(2,5)} : Edges) ∉ choices 6 5 3 := by decide
example : weight {(1,6),(1,5),(2,6),(1,4),(2,5)} = value 6 5 := by decide
example : weight {(1,7),(1,6),(2,7),(1,5),(2,6),(3,7)} = 28 ∧ value 7 6 = 27 := by decide
