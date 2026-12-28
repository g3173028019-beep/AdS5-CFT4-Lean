import AdS5CFT4.Moduli.D3FullBlackWarp
/-! Derive the nonextremal D3 charge constraint L^8=C(C+B)
from the true internal Einstein equation of the actual metric,
using the physical RR normalization previously verified in the
black breathing ansatz. No extremal relation between C and L
is assumed. The exterior radial coordinate r is not the
Einstein-frame proper coordinate. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter VolumeWarp
open scoped Topology
def properD (L C:ℝ)(F:ℝ→ℝ)(r:ℝ):ℝ:=deriv F r/slope L C r
def volumeJ (L C B r:ℝ):ℝ:=staticWeight (A L C r) (blackf B r)*properD L C (U L C) r
theorem U_jet {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    HasDerivAt (U L C) (r^3/(r^4+C)) r:=by
  unfold U
  apply (((((hasDerivAt_pow 4 r).add_const C).div_const (L^4)).log (by positivity)).div_const 4).congr_deriv
  field_simp [lp.ne',show r^4+C≠0 by positivity] <;>ring
theorem A_exp {L C r:ℝ}(lp:0<L)(rp:0<r):
    exp (4*A L C r)=(r/L)^4*exp (8*U L C r/3):=by
  unfold A
  rw [show 4*(log (r/L)+2*U L C r/3)=4*log (r/L)+8*U L C r/3 by ring,exp_add,
    show exp (4*log (r/L))=(r/L)^4 by rw [show (4:ℝ)=(4:ℕ) by norm_num,exp_natCast_mul,exp_log (by positivity)]]
theorem current_formula {L C B r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    volumeJ L C B r=r^4*(r^4-B)/(L^5*(r^4+C)):=by
  unfold volumeJ staticWeight properD
  rw [(U_jet lp Cp rp).deriv,A_exp lp rp]
  unfold blackf slope
  field_simp [lp.ne',rp.ne',(exp_pos (8*U L C r/3)).ne',show r^4+C≠0 by positivity] <;>ring
theorem current_jet {L C B r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    HasDerivAt (volumeJ L C B) (4*r^3*(r^8+2*C*r^4-C*B)/(L^5*(r^4+C)^2)) r:=by
  have E:volumeJ L C B=ᶠ[𝓝 r] (fun x=>x^4*(x^4-B)/(L^5*(x^4+C))):=by
    filter_upwards [lt_mem_nhds rp] with x xp
    exact current_formula lp Cp xp
  have hd:=(((hasDerivAt_pow 4 r).fun_mul ((hasDerivAt_pow 4 r).sub_const B)).div
    (((hasDerivAt_pow 4 r).add_const C).const_mul (L^5)) (show L^5*(r^4+C)≠0 by positivity))
  apply (hd.congr_of_eventuallyEq E).congr_deriv
  field_simp [lp.ne',show r^4+C≠0 by positivity] <;>ring
theorem current_proper_jet {L C B r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    properD L C (volumeJ L C B) r=
      4*r^4*exp (-8*U L C r/3)*(r^8+2*C*r^4-C*B)/(L^6*(r^4+C)^2):=by
  unfold properD slope
  rw [(current_jet lp Cp rp).deriv,show -8*U L C r/3= -(8*U L C r/3) by ring,exp_neg]
  field_simp [lp.ne',rp.ne',(exp_pos (8*U L C r/3)).ne',show r^4+C≠0 by positivity] <;>ring
theorem actual_force_formula {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    exp (4*A L C r)*scalarForce L (U L C r)=
      4*r^4*exp (-8*U L C r/3)*((r^4+C)^2-L^8)/(L^6*(r^4+C)^2):=by
  rw [A_exp lp rp]
  unfold scalarForce curvedS fluxScaled
  have e1:exp (8*U L C r/3)*exp (-16*U L C r/3)=exp (-8*U L C r/3):=by
    rw [←exp_add];congr 1;ring
  have e2:exp (8*U L C r/3)*exp (-40*U L C r/3)=
      exp (-8*U L C r/3)*exp (-8*U L C r):=by
    rw [←exp_add,←exp_add];congr 1;ring
  calc _=(4*r^4/L^6)*(exp (8*U L C r/3)*exp (-16*U L C r/3)-
      exp (8*U L C r/3)*exp (-40*U L C r/3)):=by ring
    _=_:=by
      rw [e1,e2,U_neg_exp lp Cp rp]
      field_simp [lp.ne',show r^4+C≠0 by positivity] <;>ring
theorem internal_equation_charge {L C B r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    properD L C (volumeJ L C B) r=exp (4*A L C r)*scalarForce L (U L C r)↔
      L^8=C*(C+B):=by
  rw [current_proper_jet lp Cp rp,actual_force_formula lp Cp rp]
  have p:0<4*r^4*exp (-8*U L C r/3):=by positivity
  have q:0<L^6*(r^4+C)^2:=by positivity
  constructor
  · intro h
    have h1:4*r^4*exp (-8*U L C r/3)*(r^8+2*C*r^4-C*B)=
      4*r^4*exp (-8*U L C r/3)*((r^4+C)^2-L^8):=
      (div_left_inj' q.ne').mp h
    have h2:=mul_left_cancel₀ p.ne' h1
    linear_combination h2
  · intro h
    have t:r^8+2*C*r^4-C*B=(r^4+C)^2-L^8:=by linear_combination h
    rw [t]
#print axioms current_formula
#print axioms current_jet
#print axioms internal_equation_charge
end AdS5CFT4.Moduli.FullBlackD3
