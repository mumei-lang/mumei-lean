import Lean

namespace ConsumerAuditFixture

theorem bv_identity (x y : BitVec 64) :
    (x * y) &&& 1 = (x &&& 1) * (y &&& 1) := by
  bv_decide

theorem ordinary : 2 + 2 = 4 := by decide

end ConsumerAuditFixture
