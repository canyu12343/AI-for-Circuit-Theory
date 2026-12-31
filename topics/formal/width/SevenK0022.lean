import SevenPieces
import SevenGridData
namespace Safe.Seven.Kernel
open Mesh Check
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
private theorem piece_22_0 : Working (grids 22) := confirmed (grids 22) [] (by decide +kernel)
theorem piece_22 : Batch grids 22 23 := entry grids 22 piece_22_0
theorem segment_22 : Batch grids 22 23 := piece_22
#print axioms segment_22
end Safe.Seven.Kernel
