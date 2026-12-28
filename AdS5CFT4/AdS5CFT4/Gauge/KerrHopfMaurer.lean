import AdS5CFT4.Gauge.KerrHopfFrame
/-! Binding the raw Hopf d-coframe to the actual cyclic quaternion
Maurer–Cartan bracket, including arbitrary unequal radial scales.
The time-coordinate gauge shift changes radial work but not the
intrinsic S³ exterior derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHopf
open AdS4CFT3.OneLoop.Frame (eps)
open Finset
open scoped BigOperators
theorem actual_cyclic_eps(i j k:Fin 3):
    eps (i+1) (j+1) (k+1)=eps i j k:=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [eps]
theorem actual_angular_d(T X Y a A U V b:ℝ)(k:Ix)(i j:Fin 3):
    dRaw T X Y a A U V b k i.succ.succ j.succ.succ=
      -(∑l:Fin 3,coframe T X Y a k l.succ.succ*2*eps (i+1) (j+1) (l+1)):=by
  simp_rw [actual_cyclic_eps]
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [dRaw,coframe,wedge,eps,Fin.sum_univ_three] <;>ring
#print axioms actual_angular_d
end AdS5CFT4.Gauge.KerrHopf
