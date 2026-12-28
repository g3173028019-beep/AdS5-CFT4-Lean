import AdS5CFT4.Moduli.TrailingGaussianAction
/-! Retarded EF time for the *moving* worldsheet, derived directly from
its polarized NG fluctuation rather than from the background EF light cone.
The new time differs only by an explicitly integrated height function.
The separate steady-source shift gives a direct check on the DC current. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing
open Real Black
def radialP(T L H β r:ℝ):ℝ:=T*c β/L^4*(r^4-(rs H β)^4)
def radialQ(T L r:ℝ):ℝ:=T*B L r
def timeJet(L H β r:ℝ):ℝ:=L^2/(c β*r^2+H^2)-L^2/(r^2+H^2)
def timeTilt(L H β r:ℝ):ℝ:= (L^2/H)*((arctan (r*sqrt (c β)/H)-Real.pi/2)/sqrt (c β)-(arctan (r/H)-Real.pi/2))
def dcTilt(L H r:ℝ):ℝ:=slope L H 1 r
theorem tilt_deriv {L H β:ℝ}(hH:0<H)(speed:β^2<1)(r:ℝ):
    HasDerivAt (timeTilt L H β) (timeJet L H β r) r:=by
  have cp:=c_pos speed;have sq:=sq_sqrt cp.le;have hs:=sqrt_pos_of_pos cp
  have a:=((hasDerivAt_id r).mul_const (sqrt (c β))).div_const H
  have b:=(hasDerivAt_id r).div_const H
  apply (((((a.arctan.sub_const _).div_const _).sub (b.arctan.sub_const _)).const_mul _)).congr_deriv
  dsimp [timeJet];have q:0<c β*r^2+H^2:=by positivity
  have u:0<r^2+H^2:=by positivity
  field_simp [hH.ne',hs.ne',q.ne',u.ne']
  rw [sq];ring
private theorem radiusFourth {H β:ℝ}(speed:β^2<1):rs H β^4=H^4/(c β)^2:=by
  calc _=(rs H β^2)^2:=by ring
       _=_:=by rw [rs_sq speed];ring
/-- Evaluate the *pulled-back* quadratic form on arbitrary independent
time/radial derivatives. No singular division by r−r_* appears. -/
theorem wave_frame {L H β r:ℝ}(hL:0<L)(hH:0<H)(hr:0<r)(speed:β^2<1)(T p q:ℝ):
    T*deriv (deriv (transArea L H r β (slope L H β r) p (q+timeJet L H β r*p))) 0=
      radialP T L H β r*q^2+2*radialQ T L r*p*q:=by
  have e:=(regular hL hH hr β).1;have cp:=c_pos speed
  have s:β^2=1-(c β)^2:=by linarith [c_sq speed]
  rw [transverse_hessian (by rw [e];linarith),e,show sqrt (1-β^2)=c β from rfl]
  unfold perpQ slope timeJet radialQ radialP lapse B
  rw [radiusFourth speed]
  have h:0<r^2+H^2:=by positivity
  have k:0<c β*r^2+H^2:=by positivity
  field_simp [h.ne',k.ne',hL.ne',hr.ne',cp.ne']
  linear_combination (norm := ring_nf) (0:ℝ)*s <;> ring_nf at * <;> try linear_combination (norm := ring_nf) 0*s
  all_goals simp [s] <;> ring
/-- Exact DC forcing: the source changes at unit rate. Its regular horizon
current propagates with no renormalization to any positive-radius cutoff. -/
theorem dc_current {L H β r:ℝ}(hL:0<L)(hH:0<H)(hr:0<r)(speed:β^2<1)(T:ℝ):
    T*(B L r*(1+B L r*β*slope L H β r)+B L r*(lapse L H r-B L r*β^2)*dcTilt L H r)/c β=
      radialQ T L (rs H β):=by
  have cp:=c_pos speed
  unfold dcTilt slope radialQ B lapse;rw [rs_sq speed]
  have h:0<r^2+H^2:=by positivity
  field_simp [hL.ne',hr.ne',cp.ne',h.ne'];ring
#print axioms tilt_deriv
#print axioms wave_frame
#print axioms dc_current
end AdS5CFT4.Moduli.Trailing
