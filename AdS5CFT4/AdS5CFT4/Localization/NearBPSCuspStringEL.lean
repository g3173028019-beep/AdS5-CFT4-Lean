import AdS5CFT4.Localization.NearBPSCuspStringAction
/-! Check the remaining radial Euler--Lagrange equation of the
selected BPS NG worldsheet, as well as the two constant cyclic
momenta. The real derivative of the original NG density and
that of its radial momentum agree pointwise. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.NearBPSCusp.StringBPS
def partialRho(r rv fv tv:ℝ):ℝ:=
  sinh r*sqrt (speedSq r rv fv tv)+
  cosh r*(sinh r*cosh r*fv^2)/sqrt (speedSq r rv fv tv)
lemma partial_rho_jet(r rv fv tv:ℝ)(Q:0<speedSq r rv fv tv):
    HasDerivAt (fun r↦lag r rv fv tv) (partialRho r rv fv tv) r:=by
  have S:=(((Real.hasDerivAt_sinh r).pow 2).mul_const (fv^2)).const_add (rv^2+tv^2)
  have E:rv^2+(sinh r)^2*fv^2+tv^2=rv^2+tv^2+(sinh r)^2*fv^2:=by ring
  have G:(rv^2+tv^2+(sinh r)^2*fv^2)≠0:=by rw [←E];exact Q.ne'
  have H:=(Real.hasDerivAt_cosh r).fun_mul (S.sqrt (by simpa [add_comm,add_left_comm,add_assoc] using G))
  convert H using 1
  · funext x
    unfold lag speedSq
    congr 2
    ring
  · unfold partialRho speedSq
    simp only [show (sinh r)^2*fv^2+(rv^2+tv^2)=rv^2+(sinh r)^2*fv^2+tv^2 by ring]
    field_simp [show sqrt (rv^2+(sinh r)^2*fv^2+tv^2)≠0 by exact Real.sqrt_ne_zero'.2 Q]
    <;> ring
lemma partial_rho_value{p:ℝ}(P:0<p)(u:ℝ):
    partialRho (rho p u) (R p u) (V p u) (thetaVel p u)=
      sqrt (b u)/(p*sqrt (a p u))+p/(b u*sqrt (b u)*sqrt (a p u)):=by
  unfold partialRho
  rw [speed_root P,sinh_rho,cosh_rho P]
  unfold V
  rw [div_pow]
  field_simp [P.ne',(a_pos p u).ne',(b_pos u).ne',show sqrt (a p u)≠0 by positivity [a_pos p u],
    show sqrt (b u)≠0 by positivity [b_pos u]]
  have A:=sq_sqrt (a_pos p u).le
  have B:=sq_sqrt (b_pos u).le
  ring_nf
  rw [show (sqrt (a p u))^4=(a p u)^2 by rw [pow_mul, A],
      show (sqrt (b u))^4=(b u)^2 by rw [pow_mul,B]]
  <;> ring_nf at *
  <;> nlinarith [A,B]
theorem radialMomentumJet{p:ℝ}(P:0<p)(u:ℝ):
    HasDerivAt (fun u↦radialMom (rho p u) (R p u) (V p u) (thetaVel p u))
      (sqrt (b u)/(p*sqrt (a p u))+p/(b u*sqrt (b u)*sqrt (a p u))) u:=by
  have A:HasDerivAt (a p) (2*u) u:=by
    unfold a;convert (((hasDerivAt_id u).pow 2).const_add 1).add_const (p^2) using 1 <;> norm_num [id]
  have B:HasDerivAt b (2*u) u:=by
    unfold b;convert ((hasDerivAt_id u).pow 2).const_add 1 using 1 <;> norm_num [id]
  have J:=((hasDerivAt_id u).fun_mul (A.sqrt (a_pos p u).ne')).fun_div
    ((B.sqrt (b_pos u).ne').const_mul p) (mul_ne_zero P.ne' (by positivity [b_pos u]))
  simp_rw [exact_radial_momentum P]
  convert J using 1
  field_simp [P.ne',show sqrt (a p u)≠0 by positivity [a_pos p u],show sqrt (b u)≠0 by positivity [b_pos u]]
  have E:=sq_sqrt (a_pos p u).le
  have F:=sq_sqrt (b_pos u).le
  ring_nf at *
  nlinarith [E,F]
theorem radial_EL{p:ℝ}(P:0<p)(u:ℝ):
    deriv (fun u↦radialMom (rho p u) (R p u) (V p u) (thetaVel p u)) u=
      deriv (fun r↦lag r (R p u) (V p u) (thetaVel p u)) (rho p u):=by
  rw [(radialMomentumJet P u).deriv,(partial_rho_jet _ _ _ _ (speed_pos P u)).deriv,
    partial_rho_value P]
#print axioms radial_EL
end AdS5CFT4.Localization.NearBPSCusp.StringBPS
