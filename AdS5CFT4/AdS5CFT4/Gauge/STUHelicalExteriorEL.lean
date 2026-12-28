import AdS5CFT4.Gauge.STUHelicalExteriorDual
/-! Actual original local Maxwell variation and real radial/time
curl dualization. EL stationarity of the local density is interpreted
with standard fixed-endpoint integration by parts; the two original
vector constraints are retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Finset
open scoped BigOperators
theorem max_local_variation(D:Data)(k:ℝ)(a dtA drA v vt vr:V)
    (ht hr dhtR dhrT:ℝ):
    HasDerivAt (fun ε:ℝ=>L D k (fun i=>a i+ε*v i)
      (fun i=>dtA i+ε*vt i) (fun i=>drA i+ε*vr i) ht hr dhtR dhrT)
      (∑i:Fin 3,(w D i*dtA i*vt i-p D i*drA i*vr i-gmass D k i*a i*v i+
        D.Q i*(dhtR-dhrT)*v i-csSource D k a i*v i)) 0:=by
  have J(c d:ℝ):HasDerivAt (fun ε:ℝ=>c+ε*d) d 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add c
  have K(i:Fin 3):HasDerivAt (fun ε:ℝ=>(w D i*(dtA i+ε*vt i)^2-p D i*(drA i+ε*vr i)^2-
    gmass D k i*(a i+ε*v i)^2)/2)
      (w D i*dtA i*vt i-p D i*drA i*vr i-gmass D k i*a i*v i) 0:=by
    apply ((((J (dtA i) (vt i)).pow 2).const_mul (w D i)).sub
      (((J (drA i) (vr i)).pow 2).const_mul (p D i)) |>.sub
      (((J (a i) (v i)).pow 2).const_mul (gmass D k i)) |>.div_const 2).congr_deriv
    simp only [zero_mul,add_zero]
    ring
  have O:HasDerivAt (fun ε:ℝ=>overlap D (fun i=>a i+ε*v i)) (overlap D v) 0:=by
    unfold overlap
    have T0:=((((J (a 0) (v 0)).const_mul (D.Q 0)).add
      ((J (a 1) (v 1)).const_mul (D.Q 1))).add ((J (a 2) (v 2)).const_mul (D.Q 2)))
    simpa only [Fin.sum_univ_three,Pi.add_def] using T0
  unfold L
  simp only [Fin.sum_univ_three]
  apply (((((K 0).add (K 1)).add (K 2)).add_const _).add_const _ |>.add
    (O.mul_const (dhtR-dhrT)) |>.sub (cs_jet D k a v)).congr_deriv
  unfold overlap
  simp only [Fin.sum_univ_three]
  ring
-- In the first constraint P'=−KKw h_t, and in the second
-- ∂tP=−KKp h_r. These imply the genuine second-order dual curl
-- via the actual partial derivatives of the same reconstructed fields.
theorem rebuilt_curvature(k:ℝ)(hk:k≠0)(t r:ℝ)
    (D:ℝ→Data)(y ht hr:ℝ→ℝ→ℝ)
    (T:∀v, hr v r= -wy (D r)/k*deriv (fun s=>y s r) v)
    (R:∀v, ht t v= -py (D v)/k*deriv (y t) v)
    {dHT dHR dYt dYr:ℝ}
    (J:HasDerivAt (fun v=>hr v r) dHR t)
    (E:HasDerivAt (ht t) dHT r)
    (FY:HasDerivAt (deriv (fun s=>y s r)) dYt t)
    (DY:HasDerivAt (fun v=>py (D v)*deriv (y t) v) dYr r):
    k*(dHR-dHT)= -wy (D r)*dYt+dYr:=by
  have T0:(fun v=>hr v r)=(fun v=> -wy (D r)/k*deriv (fun s=>y s r) v):=funext T
  rw [T0] at J
  have A:=J.unique (FY.const_mul (-wy (D r)/k))
  have R0:(fun v=> -py (D v)/k*deriv (y t) v)=(fun v=> -(py (D v)*deriv (y t) v)/k):=by funext v;ring
  have E0:(ht t)=(fun v=> -(py (D v)*deriv (y t) v)/k):=(funext R).trans R0
  rw [E0] at E
  have B:=E.unique (DY.neg.div_const k)
  rw [A,B]
  field_simp [hk]
  ring
#print axioms max_local_variation
#print axioms rebuilt_curvature
end AdS5CFT4.Gauge.STUHelicalExterior
