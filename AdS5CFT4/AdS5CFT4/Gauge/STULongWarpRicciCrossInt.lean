import AdS5CFT4.Gauge.STULongWarpRicciParts
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators

theorem cross3(B:ℝ)(b:V)(k:X):crossProduct B b 3 k=crossExpected B b 3 k:=by
  fin_cases k <;>
    norm_num [crossProduct,crossExpected,gamma,grad,δ,η,norm,Fin.sum_univ_succ] <;>ring
theorem cross4(B:ℝ)(b:V)(k:X):crossProduct B b 4 k=crossExpected B b 4 k:=by
  fin_cases k <;>
    norm_num [crossProduct,crossExpected,gamma,grad,δ,η,norm,Fin.sum_univ_succ] <;>ring

end AdS5CFT4.Gauge.STULong
