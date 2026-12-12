module
public import Erdos708.SlimChecks

@[expose] public section

/-! Each page is checked by reduction in the kernel. -/
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.Slim
private theorem page0 : Segment gridStep 0 3 := span_at (by decide +kernel)
private theorem page3 : Segment gridStep 3 6 := span_at (by decide +kernel)
private theorem page6 : Segment gridStep 6 9 := span_at (by decide +kernel)
private theorem page9 : Segment gridStep 9 12 := span_at (by decide +kernel)
private theorem page12 : Segment gridStep 12 15 := span_at (by decide +kernel)
private theorem page15 : Segment gridStep 15 18 := span_at (by decide +kernel)
private theorem page18 : Segment gridStep 18 21 := span_at (by decide +kernel)
private theorem page21 : Segment gridStep 21 24 := span_at (by decide +kernel)
private theorem page24 : Segment gridStep 24 27 := span_at (by decide +kernel)
private theorem page27 : Segment gridStep 27 30 := span_at (by decide +kernel)
private theorem page30 : Segment gridStep 30 33 := span_at (by decide +kernel)
private theorem page33 : Segment gridStep 33 36 := span_at (by decide +kernel)
private theorem page36 : Segment gridStep 36 39 := span_at (by decide +kernel)
private theorem page39 : Segment gridStep 39 42 := span_at (by decide +kernel)
private theorem page42 : Segment gridStep 42 45 := span_at (by decide +kernel)
private theorem page45 : Segment gridStep 45 48 := span_at (by decide +kernel)
private theorem page48 : Segment gridStep 48 51 := span_at (by decide +kernel)
private theorem page51 : Segment gridStep 51 54 := span_at (by decide +kernel)
private theorem page54 : Segment gridStep 54 57 := span_at (by decide +kernel)
private theorem page57 : Segment gridStep 57 60 := span_at (by decide +kernel)
private theorem page60 : Segment gridStep 60 63 := span_at (by decide +kernel)
private theorem page63 : Segment gridStep 63 66 := span_at (by decide +kernel)
private theorem page66 : Segment gridStep 66 69 := span_at (by decide +kernel)
private theorem page69 : Segment gridStep 69 72 := span_at (by decide +kernel)
private theorem page72 : Segment gridStep 72 75 := span_at (by decide +kernel)
private theorem page75 : Segment gridStep 75 78 := span_at (by decide +kernel)
private theorem page78 : Segment gridStep 78 81 := span_at (by decide +kernel)
private theorem page81 : Segment gridStep 81 84 := span_at (by decide +kernel)
private theorem page84 : Segment gridStep 84 87 := span_at (by decide +kernel)
private theorem page87 : Segment gridStep 87 90 := span_at (by decide +kernel)
private theorem page90 : Segment gridStep 90 93 := span_at (by decide +kernel)
private theorem page93 : Segment gridStep 93 96 := span_at (by decide +kernel)
private theorem page96 : Segment gridStep 96 99 := span_at (by decide +kernel)
private theorem page99 : Segment gridStep 99 102 := span_at (by decide +kernel)
private theorem page102 : Segment gridStep 102 105 := span_at (by decide +kernel)
private theorem page105 : Segment gridStep 105 108 := span_at (by decide +kernel)
theorem gridStep_pass : Segment gridStep 0 108 := (segJoin (segJoin (segJoin (segJoin (segJoin (segJoin page0 page3) (segJoin page6 page9)) (segJoin (segJoin page12 page15) (segJoin page18 page21))) (segJoin (segJoin (segJoin page24 page27) (segJoin page30 page33)) (segJoin (segJoin page36 page39) (segJoin page42 page45)))) (segJoin (segJoin (segJoin (segJoin page48 page51) (segJoin page54 page57)) (segJoin (segJoin page60 page63) (segJoin page66 page69))) (segJoin (segJoin (segJoin page72 page75) (segJoin page78 page81)) (segJoin (segJoin page84 page87) (segJoin page90 page93))))) (segJoin (segJoin page96 page99) (segJoin page102 page105)))
end Erdos708.Slim
