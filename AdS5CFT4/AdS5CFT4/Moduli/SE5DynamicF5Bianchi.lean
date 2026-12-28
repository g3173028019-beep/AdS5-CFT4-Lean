import AdS5CFT4.Moduli.SE5DynamicChiralMatter
import AdS5CFT4.Moduli.SE5ChiralGaugeClosure
import AdS5CFT4.Moduli.RomansSE5PageVacuum
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicF5Bianchi
open Complex Real AdS5CFT4.Moduli.RomansSE5
open AdS5CFT4.Moduli.SE5DynamicChiralMatter (M N Q)
open AdS5CFT4.Moduli.SE5ChiralGaugeClosure (s Two wedge4 retained)
def J(a b:I):ℝ:=two 0 1 a b+two 2 3 a b
def ang(p:ℂ)(a b:I):ℝ:=2*(p.re*omR a b-p.im*omI a b)
def topW(F G:I→I→ℝ):ℝ:=wedge4 F G 0 1 2 3
lemma actual_J2:topW J J=2:=by norm_num [topW,wedge4,J,two,e]
lemma actual_omega_wedge(p q:ℂ):topW (ang p) (ang q)=8*(p.re*q.re+p.im*q.im):=by
 norm_num [topW,wedge4,ang,omR,omI,two,e];ring
def hm(r u P b c:ℝ):ℂ:=M r u 0 0 0 0 P b c 0
def fm(r u P b c:ℝ):ℂ:=Complex.I*N r u 0 0 0 0 P b c 0
def h0(r:ℝ):ℂ:=3*Complex.I*r
def f0(r:ℝ):ℂ:= -3*r
lemma actual_hm(r u P b c:ℝ):hm r u P b c=((u+r*c/2:ℝ):ℂ)+Complex.I*((r*P:ℝ):ℂ):=by
 apply Complex.ext <;>simp [hm,M,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dp,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dz,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dw,AdS5CFT4.Moduli.SE5DynamicChiralMatter.xp,AdS5CFT4.Moduli.SE5DynamicChiralMatter.z,AdS5CFT4.Moduli.SE5DynamicChiralMatter.w,Complex.mul_re,Complex.mul_im] <;>ring
lemma actual_fm(r u P b c:ℝ):fm r u P b c=((-(r*(P-b)):ℝ):ℂ)+Complex.I*((u-r*c/2:ℝ):ℂ):=by
 apply Complex.ext <;>simp [fm,N,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dm,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dz,AdS5CFT4.Moduli.SE5DynamicChiralMatter.dw,AdS5CFT4.Moduli.SE5DynamicChiralMatter.xm,AdS5CFT4.Moduli.SE5DynamicChiralMatter.xp,AdS5CFT4.Moduli.SE5DynamicChiralMatter.z,AdS5CFT4.Moduli.SE5DynamicChiralMatter.w,Complex.mul_re,Complex.mul_im] <;>ring
def source15(r u P b c:ℝ):ℝ:=
 (topW (ang (hm r u P b c)) (ang (f0 r))-topW (ang (h0 r)) (ang (fm r u P b c)))/topW J J
lemma actual_source15(r u P b c:ℝ):source15 r u P b c= -24*r*u:=by
 unfold source15
 rw [actual_J2,actual_omega_wedge,actual_omega_wedge,actual_hm,actual_fm]
 simp [h0,f0,Complex.mul_re,Complex.mul_im];ring
def w2(a b c d:ℝ):ℝ:=a*d-b*c
def source24(r u v P R b B c C:ℝ):ℝ:=
 (topW (ang (hm r u P b c)) (ang (fm r v R B C))-topW (ang (hm r v R B C)) (ang (fm r u P b c)))/topW J J
lemma actual_source24(r u v P R b B c C:ℝ):source24 r u v P R b B c C= -8*r*w2 u v (Q P b) (Q R B)+2*r^2*w2 c C b B:=by
 unfold source24
 rw [actual_J2,actual_omega_wedge,actual_omega_wedge,actual_hm,actual_fm,actual_hm,actual_fm]
 simp [Q,w2,Complex.mul_re,Complex.mul_im] <;>ring
lemma actual_bjet(phi a:ℝ→ℝ)(t dPhi da:ℝ)(hPhi:HasDerivAt phi dPhi t)(ha:HasDerivAt a da t):HasDerivAt (fun x=>Real.exp (phi x)*a x) (Real.exp (phi t)*dPhi*a t+Real.exp (phi t)*da) t:=by
 apply (hPhi.exp.mul ha).congr_deriv;ring
lemma actual_db(phi a A c C da dA:ℝ)(hh:da=dA):Real.exp phi*(c*A+da)-Real.exp phi*(C*a+dA)=w2 c C (Real.exp phi*a) (Real.exp phi*A):=by rw [hh];unfold w2;ring
def Zflux(r:ℝ):ℝ:=1-6*r^2
lemma actual_Zjet(r:ℝ):HasDerivAt Zflux (-12*r) r:=by
 convert (((hasDerivAt_pow 2 r).const_mul (6:ℝ)).const_sub 1) using 1
 · funext t;unfold Zflux;ring
 · norm_num <;>ring
lemma actual_K1jet(r q:ℝ→ℝ)(t dr dq:ℝ)(hr:HasDerivAt r dr t)(hq:HasDerivAt q dq t):
 HasDerivAt (fun x=> -4*(r x)^2*q x) (-8*r t*dr*q t-4*(r t)^2*dq) t:=by
 apply (((hr.fun_pow 2).const_mul (-4)).mul hq).congr_deriv;norm_num <;>ring
def dQ(F b B c C:ℝ):ℝ:= -3*F-w2 c C b B/2
def row15(r u:ℝ):ℝ:=2*(-12*r*u)
def row24(r u v P R b B c C F:ℝ):ℝ:=
 -8*r*w2 u v (Q P b) (Q R B)-4*r^2*dQ F b B c C+2*Zflux r*F-2*F
lemma actual_Bianchi15(r u P b c:ℝ):row15 r u=source15 r u P b c:=by rw [actual_source15];unfold row15;ring
lemma actual_Bianchi24(r u v P R b B c C F:ℝ):row24 r u v P R b B c C F=source24 r u v P R b B c C:=by
 rw [actual_source24];unfold row24 Zflux dQ;ring
def row42(r dF p:ℝ)(F:Two)(a b c d:I):ℝ:= -dF-4/(s r)^2*(-4*r^2*p)-wedge4 F F a b c d
def row51(T:ℝ):ℝ:=8*T
lemma actual_Bianchi42(r dF p:ℝ)(F:Two)(a b c d:I):row42 r dF p F a b c d= -retained r dF p F a b c d:=by unfold row42 retained;ring
lemma actual_Bianchi51(T:ℝ):row51 T=0↔16*T=0:=by unfold row51;constructor <;>intro h <;>linarith
#print axioms actual_J2
#print axioms actual_omega_wedge
#print axioms actual_source15
#print axioms actual_source24
#print axioms actual_db
#print axioms actual_K1jet
#print axioms actual_Bianchi15
#print axioms actual_Bianchi24
#print axioms actual_Bianchi42
#print axioms actual_Bianchi51
end AdS5CFT4.Moduli.SE5DynamicF5Bianchi
