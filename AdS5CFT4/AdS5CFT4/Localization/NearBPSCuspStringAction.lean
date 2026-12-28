import AdS5CFT4.Localization.NearBPSCuspStringProfile
/-! Original selected static Nambu--Goto action in global AdS₃×S¹.
On the explicit BPS profiles the actual spatial induced speed is
a(p,u)^(-1/2). Both independent canonical endpoint momenta are
1/p. The physical overall tension is supplied separately.
-/
noncomputable section
open Real
namespace AdS5CFT4.Localization.NearBPSCusp.StringBPS
def speedSq(r rv fv tv:ℝ):ℝ:=rv^2+(sinh r)^2*fv^2+tv^2
def lag(r rv fv tv:ℝ):ℝ:=cosh r*sqrt (speedSq r rv fv tv)
lemma actual_speed{p:ℝ}(P:0<p)(u:ℝ):
    speedSq (rho p u) (R p u) (V p u) (thetaVel p u)=(a p u)⁻¹:=by
  unfold speedSq R V thetaVel
  rw [sinh_rho]
  simp only [div_pow,mul_pow,Real.sq_sqrt (b_pos u).le,Real.sq_sqrt (a_pos p u).le]
  unfold a b
  field_simp [P.ne',show 1+u^2≠0 by positivity,show 1+u^2+p^2≠0 by positivity]
  <;> ring
lemma speed_pos{p:ℝ}(P:0<p)(u:ℝ):0<speedSq (rho p u) (R p u) (V p u) (thetaVel p u):=by
  rw [actual_speed P];positivity [a_pos p u]
lemma speed_root{p:ℝ}(P:0<p)(u:ℝ):
    sqrt (speedSq (rho p u) (R p u) (V p u) (thetaVel p u))=(sqrt (a p u))⁻¹:=by
  rw [actual_speed P,Real.sqrt_inv]
theorem actual_lag{p:ℝ}(P:0<p)(u:ℝ):
    lag (rho p u) (R p u) (V p u) (thetaVel p u)=p⁻¹:=by
  unfold lag
  rw [cosh_rho P,speed_root P]
  field_simp [P.ne',show sqrt (a p u)≠0 by positivity [a_pos p u]]
def thetaMom(r rv fv tv:ℝ):ℝ:=cosh r*tv/sqrt (speedSq r rv fv tv)
def phiMom(r rv fv tv:ℝ):ℝ:=cosh r*(sinh r)^2*fv/sqrt (speedSq r rv fv tv)
def radialMom(r rv fv tv:ℝ):ℝ:=cosh r*rv/sqrt (speedSq r rv fv tv)
lemma theta_jet(r rv fv tv:ℝ)(Q:0<speedSq r rv fv tv):
    HasDerivAt (lag r rv fv) (thetaMom r rv fv tv) tv:=by
  have H:=((hasDerivAt_id tv).pow 2).const_add (rv^2+(sinh r)^2*fv^2)
  convert (H.sqrt Q.ne').const_mul (cosh r) using 1
  · rfl
  · unfold thetaMom speedSq
    norm_num [Pi.pow_apply,id]
    have Z:sqrt (rv^2+(sinh r)^2*fv^2+tv^2)≠0:=Real.sqrt_ne_zero'.2 Q
    field_simp [Z]
    <;> ring

lemma phi_jet(r rv fv tv:ℝ)(Q:0<speedSq r rv fv tv):
    HasDerivAt (fun v↦lag r rv v tv) (phiMom r rv fv tv) fv:=by
  have H:=((((hasDerivAt_id fv).pow 2).const_mul ((sinh r)^2)).const_add (rv^2)).add_const (tv^2)
  convert (H.sqrt Q.ne').const_mul (cosh r) using 1
  · rfl
  · unfold phiMom speedSq
    norm_num [Pi.pow_apply,id]
    have Z:sqrt (rv^2+(sinh r)^2*fv^2+tv^2)≠0:=Real.sqrt_ne_zero'.2 Q
    field_simp [Z]
    <;> ring

lemma radial_jet(r rv fv tv:ℝ)(Q:0<speedSq r rv fv tv):
    HasDerivAt (fun v↦lag r v fv tv) (radialMom r rv fv tv) rv:=by
  have H:=(((hasDerivAt_id rv).pow 2).add_const ((sinh r)^2*fv^2)).add_const (tv^2)
  convert (H.sqrt Q.ne').const_mul (cosh r) using 1
  · rfl
  · unfold radialMom speedSq
    norm_num [Pi.pow_apply,id]
    have Z:sqrt (rv^2+(sinh r)^2*fv^2+tv^2)≠0:=Real.sqrt_ne_zero'.2 Q
    field_simp [Z]
    <;> ring

theorem exact_theta_momentum{p:ℝ}(P:0<p)(u:ℝ):
    thetaMom (rho p u) (R p u) (V p u) (thetaVel p u)=p⁻¹:=by
  unfold thetaMom
  rw [cosh_rho P,speed_root P]
  unfold thetaVel
  field_simp [P.ne',a_pos p u |>.ne',show sqrt (a p u)≠0 by positivity [a_pos p u]]
  rw [Real.sq_sqrt (a_pos p u).le]
theorem exact_phi_momentum{p:ℝ}(P:0<p)(u:ℝ):
    phiMom (rho p u) (R p u) (V p u) (thetaVel p u)=p⁻¹:=by
  unfold phiMom
  rw [speed_root P,cosh_rho P,sinh_rho]
  unfold V
  rw [div_pow,Real.sq_sqrt (b_pos u).le]
  field_simp [P.ne',(a_pos p u).ne',(b_pos u).ne',show sqrt (a p u)≠0 by positivity [a_pos p u]]
  rw [Real.sq_sqrt (a_pos p u).le]
  <;> ring
theorem exact_radial_momentum{p:ℝ}(P:0<p)(u:ℝ):
    radialMom (rho p u) (R p u) (V p u) (thetaVel p u)=u*sqrt (a p u)/(p*sqrt (b u)):=by
  unfold radialMom
  rw [cosh_rho P,speed_root P]
  unfold R
  field_simp [P.ne',show sqrt (a p u)≠0 by positivity [a_pos p u],show sqrt (b u)≠0 by positivity [b_pos u]]
  <;> ring
#print axioms actual_lag
#print axioms exact_theta_momentum
#print axioms exact_phi_momentum
end AdS5CFT4.Localization.NearBPSCusp.StringBPS
