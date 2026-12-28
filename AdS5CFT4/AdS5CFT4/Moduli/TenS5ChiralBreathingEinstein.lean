import AdS5CFT4.Moduli.TenS5ChiralBreathingPage
noncomputable section
namespace AdS5CFT4.Moduli.ChiralBreathingEinstein
open Finset Real Matrix
open AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralTTBackreaction (boxNorm actual_boxNorm metricRead)
open AdS5CFT4.Moduli.ChiralBreathingPage (Cform Bform pair M5 actual_trace_constraint)
open scoped BigOperators Matrix
lemma actual_pair_norm(y:Vec)(hy:(∑i:Axis,y i^2)=1)(x q u v:ℝ):pair (Cform x q y) (Cform u v y)+pair (Bform x q y) (Bform u v y)=x*u+q*v:=by
 have E(i j:Axis):Cform x q y i j*Cform u v y i j+Bform x q y i j*Bform u v y i j=(x*u+q*v)*(wr y i j*wr y i j+wi y i j*wi y i j):=by unfold Cform Bform;ring
 calc _=(x*u+q*v)*(∑i:Axis,S y i i)/2:=by unfold pair;rw [←add_div,←sum_add_distrib];simp_rw [←sum_add_distrib,E,←mul_sum];unfold S;ring
      _=_:=by rw [actual_trace,hy];ring
/-- Original IIB A.10 stress weights and standard product exterior/Hodge identities. -/
def rawNorm(d p:ℝ):ℝ:=3*(2*d)+6*(9*p)
def gExt(D d p g:ℝ):ℝ:=(2*D)/4-g*rawNorm d p/48
def gInt(d p:ℝ):ℝ:=((2*(2*d)+6*(9*p))/4-5*rawNorm d p/48)/5
lemma actual_gExt(D d p g:ℝ):gExt D d p g=D/2-g*(d+9*p)/8:=by unfold gExt rawNorm;ring
lemma actual_gInt(d p:ℝ):gInt d p=(3*d+63*p)/40:=by unfold gInt rawNorm;ring
def flux(p U t:ℝ):ℝ:=(4-t*(3*p/2))*exp (t*(-5*U))
def fluxInt(p U t:ℝ):ℝ:=(flux p U t)^2/4*exp (t*(2*U))
def fluxExt(p U t:ℝ):ℝ:= -((flux p U t)^2/4*exp (t*(-10*U/3)))
lemma actual_flux_jet(p U:ℝ):HasDerivAt (flux p U) (-3*p/2-20*U) 0:=by
 unfold flux
 apply ((((hasDerivAt_id' (0:ℝ)).mul_const (3*p/2)).const_sub 4).mul (((hasDerivAt_id' (0:ℝ)).mul_const (-5*U)).exp)).congr_deriv
 norm_num <;>ring
lemma actual_fluxInt_jet(p U:ℝ):HasDerivAt (fluxInt p U) (-3*p-32*U) 0:=by
 unfold fluxInt
 apply ((((actual_flux_jet p U).fun_pow 2).div_const 4).mul (((hasDerivAt_id' (0:ℝ)).mul_const (2*U)).exp)).congr_deriv
 norm_num [flux] <;>ring
lemma actual_fluxExt_jet(p U:ℝ):HasDerivAt (fluxExt p U) (3*p+160*U/3) 0:=by
 unfold fluxExt
 apply (((((actual_flux_jet p U).fun_pow 2).div_const 4).mul (((hasDerivAt_id' (0:ℝ)).mul_const (-10*U/3)).exp)).neg).congr_deriv
 norm_num [flux] <;>ring
/-- Original warped Ricci derivative from standard warped product and Weyl identities.
 TT trace zero and disjoint additional mixed F5 support. Actual flux jets above. -/
def intResidual(U box p d:ℝ):ℝ:= -box-deriv (fluxInt p U) 0-gInt d p
def extResidual(R g U box D d p:ℝ):ℝ:=R+(5/3)*g*box-(-4*g+g*deriv (fluxExt p U) 0)-gExt D d p g
lemma actual_intResidual(U box p d:ℝ):intResidual U box p d=32*U-box+57*p/40-3*d/40:=by
 unfold intResidual;rw [(actual_fluxInt_jet p U).deriv,actual_gInt];ring
lemma actual_extResidual(R g U box D d p:ℝ):extResidual R g U box D d p=R-(-4*g+D/2-p*g/2)-(5/3)*g*intResidual U box p d:=by
 unfold extResidual;rw [(actual_fluxExt_jet p U).deriv,actual_gExt,actual_intResidual];ring
theorem actual_BHS_breathing(y:Vec)(hy:(∑i:Axis,y i^2)=1)(x q bx bq d:ℝ)(h:M5)
 (jet:-h.trace=(5/3)*h.trace+∑i:Axis,metricRead x q y i i)(hx:bx= -3*x)(hq:bq= -3*q):
 intResidual (h.trace/10) (-3/80*boxNorm x q bx bq d) (x^2+q^2) d=0:=by
 have H:=(actual_trace_constraint x q y hy h jet).2.1
 rw [H,actual_intResidual,actual_boxNorm x q bx bq d hx hq];ring
theorem actual_BHS_external(y:Vec)(hy:(∑i:Axis,y i^2)=1)(x q bx bq d R g D:ℝ)(h:M5)
 (jet:-h.trace=(5/3)*h.trace+∑i:Axis,metricRead x q y i i)(hx:bx= -3*x)(hq:bq= -3*q):
 extResidual R g (h.trace/10) (-3/80*boxNorm x q bx bq d) D d (x^2+q^2)=R-(-4*g+D/2-(x^2+q^2)*g/2):=by
 rw [actual_extResidual,actual_BHS_breathing y hy x q bx bq d h jet hx hq];ring
#print axioms actual_pair_norm
#print axioms actual_gExt
#print axioms actual_gInt
#print axioms actual_flux_jet
#print axioms actual_fluxInt_jet
#print axioms actual_fluxExt_jet
#print axioms actual_intResidual
#print axioms actual_extResidual
#print axioms actual_BHS_breathing
#print axioms actual_BHS_external
end AdS5CFT4.Moduli.ChiralBreathingEinstein
