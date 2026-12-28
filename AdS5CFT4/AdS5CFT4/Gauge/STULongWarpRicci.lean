import AdS5CFT4.Gauge.STULongWarpRicciDeriv
import AdS5CFT4.Gauge.STULongWarpRicciTrace
import AdS5CFT4.Gauge.STULongWarpRicciCross
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
def Ric(B:ℝ)(b:V)(H:V2)(D:N→N→N→N→ℝ)(j k:X):ℝ:=
  (∑i:X,((gammaD B b H i i j k+baseLiftD D i i j k)-
    (gammaD B b H k i j i+baseLiftD D k i j i)))+traceProduct B b j k-crossProduct B b j k
def RicExpected(B:ℝ)(b:V)(H:V2)(D:N→N→N→N→ℝ)(j k:X):ℝ:=
  liftRic D j k+(if j.val<3 then
    if k.val<3 then 2*δ j k*η j*lap H-6*grad b j*grad b k else 0
    else if k.val<3 then 0 else -exp (6*B)*δ j k*lap H)
theorem actual_Ric(B:ℝ)(b:V)(H:V2)(D:N→N→N→N→ℝ)(sym:∀a c,H a c=H c a)(j k:X):
    Ric B b H D j k=RicExpected B b H D j k:=by
  have T: (∑i:X,((gammaD B b H i i j k+baseLiftD D i i j k)-
    (gammaD B b H k i j i+baseLiftD D k i j i)))=
      derivRic B b H j k+liftRic D j k:=by
    unfold derivRic
    rw [←true_base_lift D j k,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
  unfold Ric
  rw [T,actual_derivRic B b H sym,actual_traceProduct,actual_crossProduct]
  unfold RicExpected derivExpected traceExpected crossExpected
  repeat' split <;>ring
#print axioms actual_Ric
end AdS5CFT4.Gauge.STULong
