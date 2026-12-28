import AdS5CFT4.Gauge.STULongWarpRicciParts
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
theorem actual_derivRic(B:ℝ)(b:V)(H:V2)(sym:∀a c,H a c=H c a)(j k:X):
    derivRic B b H j k=derivExpected B b H j k:=by
  have A:=sym 0 1
  have C:=sym 0 2
  have D:=sym 1 2
  fin_cases j <;>fin_cases k <;>
    norm_num [derivRic,derivExpected,gammaD,lap,norm,liftH,grad,δ,η,Fin.sum_univ_succ] <;>
    (try simp only [A,C,D]) <;> ring

#print axioms actual_derivRic
end AdS5CFT4.Gauge.STULong
