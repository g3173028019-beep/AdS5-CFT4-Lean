import AdS5CFT4.Moduli.CoulombBerryTransportCore
/-! Exact parallel transport of the actual normalized positive
eigenframe around one closed great circle. No adiabatic
evolution theorem is assumed or concluded. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding.Berry
open SUSY.Scalar SUSY.MassiveRest Matrix Real
open scoped Matrix InnerProductSpace Matrix.Norms.Elementwise

theorem transport_deriv (K:M4)(t:ℝ):HasDerivAt (transport K) (transportD K t) t:=by
  have h:HasDerivAt (fun x:ℝ=>x/2) (1/2) t:=by simpa using (hasDerivAt_id t).div_const 2
  have C:HasDerivAt (fun x:ℝ=>cos (x/2)) (-sin (t/2)/2) t:=by
    simpa only [Function.comp_def,div_eq_mul_inv,one_mul] using (Real.hasDerivAt_cos (t/2)).comp t h
  have S:HasDerivAt (fun x:ℝ=>sin (x/2)) (cos (t/2)/2) t:=by
    rw [show (cos (t/2))/2=cos (t/2)*(1/2) by ring]
    exact (Real.hasDerivAt_sin (t/2)).comp t h
  unfold transport transportD
  exact (C.smul_const (1:M4)).sub (S.smul_const K)

/-- The transported frame's tangential derivative vanishes in the
actual positive eigenspace. -/
theorem actual_parallel_equation {n v:E6}(hn:‖n‖=1)(hv:‖v‖=1)
    (orth:inner ℝ n v=0)(t:ℝ):
    (circleFrame n v t)ᴴ*
      (deriv (circleFrame n v) t*transport (leftMaurer n v) t+
      circleFrame n v t*deriv (transport (leftMaurer n v)) t)=0:=by
  rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,
    actual_circle_connection hn hv orth,circle_frame_metric hn hv orth,Matrix.one_mul,
    (transport_deriv _ _).deriv,transport_ODE hn hv orth,add_neg_cancel]

#print axioms transport_deriv
#print axioms actual_parallel_equation
end AdS5CFT4.Moduli.YukawaWinding.Berry
