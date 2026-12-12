import Model
open Elevator Floor

def main : IO Unit := do
  let conflicts := allPanels.filter fun p => !test (eligible p)
  IO.println s!"{conflicts.length} of {allPanels.length} panels conflict under the single-press reading."
  for xs in [[],[four],[six,three],[three,five,two],[six,five,four,three,two,one]] do
    let keys := eligible xs
    IO.println s!"{repr xs} => {repr (best keys)}"
    for d in [0,2,3,8] do
      IO.println s!"  d={d}, regrets={repr (keys.map (fun i => (i, regret keys d i)))}"
