import AdS5CFT4.Gauge.STULongWarpRicciCrossExt
import AdS5CFT4.Gauge.STULongWarpRicciCrossInt
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators

theorem actual_crossProduct(B:ℝ)(b:V)(j k:X):
    crossProduct B b j k=crossExpected B b j k:=by
  fin_cases j
  · exact cross0 B b k
  · exact cross1 B b k
  · exact cross2 B b k
  · exact cross3 B b k
  · exact cross4 B b k

#print axioms actual_crossProduct
end AdS5CFT4.Gauge.STULong
