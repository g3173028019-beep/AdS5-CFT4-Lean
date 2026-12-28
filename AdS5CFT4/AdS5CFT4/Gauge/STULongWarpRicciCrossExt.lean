import AdS5CFT4.Gauge.STULongWarpRicciParts
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators

theorem cross0(B:ℝ)(b:V)(k:X):crossProduct B b 0 k=crossExpected B b 0 k:=by
  fin_cases k <;>
    norm_num [crossProduct,crossExpected,gamma,grad,δ,η,norm,Fin.sum_univ_succ] <;>ring
theorem cross1(B:ℝ)(b:V)(k:X):crossProduct B b 1 k=crossExpected B b 1 k:=by
  fin_cases k <;>
    norm_num [crossProduct,crossExpected,gamma,grad,δ,η,norm,Fin.sum_univ_succ] <;>ring
theorem cross2(B:ℝ)(b:V)(k:X):crossProduct B b 2 k=crossExpected B b 2 k:=by
  fin_cases k <;>
    norm_num [crossProduct,crossExpected,gamma,grad,δ,η,norm,Fin.sum_univ_succ] <;>ring

end AdS5CFT4.Gauge.STULong
