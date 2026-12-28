import AdS5CFT4.Gauge.STUCriticalSusceptibility
/-! Fixed physical-temperature one-charge STU branch tangent at
x_c=√2. Use r=R+h(x), where the regular EF horizon R=0 stays
fixed as x varies. The critical tangent has no T, μ or ε source
to first order but its physical charge-density variation is
strictly nonzero. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter AdS5CFT4.Moduli.STU
open scoped Topology
def hPath(T x:ℝ):ℝ:=fixedT_h T x
def qPath(T x:ℝ):ℝ:=hPath T x^2*x^2
def MPath(T x:ℝ):ℝ:=hPath T x^4*(1+x^2)
def rPath(T R x:ℝ):ℝ:=R+hPath T x
def hD(T x:ℝ):ℝ:= -hPath T x*x^3/((1+x^2)*(2+x^2))
def qD(T x:ℝ):ℝ:=2*hPath T x*hD T x*x^2+2*x*hPath T x^2
def MD(T x:ℝ):ℝ:=4*hPath T x^3*hD T x*(1+x^2)+2*x*hPath T x^4
theorem true_Hroot_jet(x:ℝ):HasDerivAt root (x/root x) x:=by
  unfold root
  apply ((((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity:1+x^2≠0))).congr_deriv
  norm_num
  ring
theorem actual_h_jet(T x:ℝ):HasDerivAt (hPath T) (hD T x) x:=by
  have P:root x^2=1+x^2:=sq_sqrt (by positivity)
  unfold hD hPath fixedT_h
  apply (((true_Hroot_jet x).const_mul (2*π*T)).div ((hasDerivAt_pow 2 x).const_add 2) (by positivity)).congr_deriv
  norm_num
  field_simp [(root_pos x).ne',show 1+x^2≠0 by positivity,show 2+x^2≠0 by positivity]
  ring_nf
  rw [P]
  ring
theorem actual_q_jet(T x:ℝ):HasDerivAt (qPath T) (qD T x) x:=by
  unfold qPath qD
  apply (((actual_h_jet T x).pow 2).mul (hasDerivAt_pow 2 x)).congr_deriv
  norm_num <;>ring
theorem actual_M_jet(T x:ℝ):HasDerivAt (MPath T) (MD T x) x:=by
  unfold MPath MD
  apply (((actual_h_jet T x).pow 4).mul ((hasDerivAt_pow 2 x).const_add 1)).congr_deriv
  norm_num <;>ring
theorem actual_r_jet(T R x:ℝ):HasDerivAt (rPath T R) (hD T x) x:=
  (actual_h_jet T x).const_add R
theorem hPath_pos{T:ℝ}(tp:0<T)(x:ℝ):0<hPath T x:=(actual_fixed_temperature tp x).1
theorem criticalX_sq:criticalX^2=2:=sq_sqrt (by norm_num)
theorem criticalX_pos:0<criticalX:=by unfold criticalX;positivity
theorem actual_critical_hD(T:ℝ):hD T criticalX= -hPath T criticalX*criticalX/6:=by
  unfold hD
  rw [show criticalX^3=criticalX^2*criticalX by ring,criticalX_sq]
  ring
theorem actual_critical_qD(T:ℝ):qD T criticalX=4*hPath T criticalX^2*criticalX/3:=by
  unfold qD
  rw [actual_critical_hD]
  rw [criticalX_sq]
  ring
theorem actual_critical_MD(T:ℝ):MD T criticalX=0:=by
  unfold MD
  rw [actual_critical_hD,criticalX_sq]
  ring
theorem actual_critical_source_tangent {G T:ℝ}(gp:0<G)(tp:0<T):
    HasDerivAt (fun x=>temp (hPath T x) x) 0 criticalX∧
    HasDerivAt (fixedT_mu T) 0 criticalX∧
    HasDerivAt (fun x=>energy G (hPath T x) x) 0 criticalX∧
    HasDerivAt (fixedT_rho G T) (3*π^2*T^3/(32*G)) criticalX:=by
  have C:(fun x=>temp (hPath T x) x)=fun _=>T:=funext (fun x=>(actual_fixed_temperature tp x).2.1)
  refine ⟨?_,?_,?_,?_⟩
  · rw [C];exact hasDerivAt_const _ _
  · have D:=actual_fixedT_mu_jet tp criticalX
    rw [criticalX_sq] at D
    simpa using D
  · have D:=((actual_M_jet T criticalX).const_mul 3).div_const (16*π*G)
    rw [actual_critical_MD] at D
    simpa [energy,MPath,mul_assoc] using D
  · have D:=actual_fixedT_rho_jet G T criticalX
    unfold rhoShapeD densityScale at D
    rw [show criticalX^4=(criticalX^2)^2 by ring,criticalX_sq] at D
    convert D using 1
    norm_num
    ring
theorem critical_nontrivial_density {G T:ℝ}(gp:0<G)(tp:0<T):
    0<deriv (fixedT_rho G T) criticalX:=by
  rw [(actual_critical_source_tangent gp tp).2.2.2.deriv]
  positivity
#print axioms actual_critical_source_tangent
#print axioms critical_nontrivial_density
end AdS5CFT4.Gauge.STUCritical
