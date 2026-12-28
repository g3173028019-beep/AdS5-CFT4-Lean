import AdS5CFT4.Moduli.TenS5ChiralStaticAmbientJet
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators
lemma actual_dH(t:Vec)(F:Three)(o:ℝ)(u:Vec)(i j k:Axis)(hp:Δ t u≠0)(sw:F j i k= -F i j k)(cyc:F k i j=F i j k):
 extD (Hfun t F o) u i j k=(-o*weight t i j k-2*weight (sqT t) i j k+2*r t u*weight t i j k)*F i j k+
 4*wedge (fun a=>t a^2*z t u a-r t u*t a*z t u a) (rad t F u) i j k/Δ t u:=by
 unfold extD weight wedge sqT
 rw [(actual_HJet t F o u i j k hp).deriv,(actual_HJet t F o u j i k hp).deriv,(actual_HJet t F o u k i j hp).deriv,sw,cyc]
 field_simp [hp] <;>ring
def tr(t:Vec):ℝ:=∑i:Axis,t i
def W(t:Vec)(i:Axis):ℝ:=2*t i^2-tr t*t i
/-- Original (5,3) real component residual with external scalar mass
and complementary triple sum o. Correct IIB sign given fixed-F5
background electric coefficient −Δ(TrT−2r)volE. -/
def residual(t:Vec)(F:Three)(o m:ℝ)(u:Vec)(i j k:Axis):ℝ:=m*F i j k+extD (Hfun t F o) u i j k+(tr t-2*r t u)*(Δ t u*extD (omega t F) u i j k)
theorem actual_residual(t:Vec)(F:Three)(s o s2 m:ℝ)(u:Vec)(i j k:Axis)(hp:Δ t u≠0)(sw:F j i k= -F i j k)(cyc:F k i j=F i j k)
 (h1:weight t i j k*F i j k=s*F i j k)(h2:weight (sqT t) i j k*F i j k=s2*F i j k)(hs:tr t=s+o):
 residual t F o m u i j k=(m+s^2-2*s2)*F i j k+2*wedge (fun a=>W t a*z t u a) (rad t F u) i j k/Δ t u:=by
 unfold residual;rw [actual_dH t F o u i j k hp sw cyc,actual_dOmega t F u i j k hp sw cyc]
 have E:(-o*weight t i j k-2*weight (sqT t) i j k+2*r t u*weight t i j k)*F i j k=(-o*s-2*s2+2*r t u*s)*F i j k:=by linear_combination -o*h1-2*h2+2*r t u*h1
 rw [E,h1];unfold W wedge;rw [hs];field_simp [hp] <;>ring
/-- Actual wedge test on three tangent vectors (standard alternating
multilinear exterior evaluation input). W=cI at the SL6 stationary
point gives normal covector cz, hence all physical tangent rows zero. -/
def wedgeTest(v:Vec)(F:Two)(x y z0:Vec):ℝ:=
 (∑i:Axis,v i*x i)*(∑j:Axis,∑k:Axis,F j k*y j*z0 k)-
 (∑i:Axis,v i*y i)*(∑j:Axis,∑k:Axis,F j k*x j*z0 k)+
 (∑i:Axis,v i*z0 i)*(∑j:Axis,∑k:Axis,F j k*x j*y k)
lemma actual_stationary_wedge(t:Vec)(c:ℝ)(stat:∀a,W t a=c)(u:Vec)(F:Two)(x y z0:Vec)
 (hx:∑i:Axis,z t u i*x i=0)(hy:∑i:Axis,z t u i*y i=0)(hz:∑i:Axis,z t u i*z0 i=0):
 wedgeTest (fun i=>W t i*z t u i) F x y z0=0:=by
 unfold wedgeTest;simp_rw [stat,mul_assoc,←mul_sum,hx,hy,hz];ring
/-- Generic triple complementary basis labels: e permutes 6 actual
ambient coordinates, oriented sign on beta may be chosen from ambient
Hodge orientation. Eigenweight independent of this sign. -/
def sI(t:Vec)(e:Equiv.Perm Axis):ℝ:=t (e 0)+t (e 1)+t (e 2)
def sJ(t:Vec)(e:Equiv.Perm Axis):ℝ:=t (e 3)+t (e 4)+t (e 5)
lemma actual_trace_split(t:Vec)(e:Equiv.Perm Axis):tr t=sI t e+sJ t e:=by
 have H:=Equiv.sum_comp e t
 unfold tr sI sJ;rw [←H];simp [Fin.sum_univ_succ,add_assoc]
lemma δweight(t:Vec)(a b c i j k:Axis):
 (t i+t j+t k)*(delta a i*delta b j*delta c k)=(t a+t b+t c)*(delta a i*delta b j*delta c k):=by
 by_cases h:a=i <;>by_cases p:b=j <;>by_cases q:c=k <;>simp [delta,h,p,q]
lemma actual_eps_weight(t:Vec)(a b c i j k:Axis):
 weight t i j k*eps a b c i j k=(t a+t b+t c)*eps a b c i j k:=by
 unfold weight eps
 linear_combination δweight t a b c i j k-δweight t a c b i j k-δweight t b a c i j k+δweight t c a b i j k+δweight t b c a i j k-δweight t c b a i j k
lemma actual_eps_swap(a b c i j k:Axis):eps a b c j i k= -eps a b c i j k:=by unfold eps;ring
lemma actual_eps_cycle(a b c i j k:Axis):eps a b c k i j=eps a b c i j k:=by unfold eps;ring
def mass(t:Vec)(e:Equiv.Perm Axis):ℝ:=2*sI (sqT t) e-(sI t e)^2
/-- Actual scalar stationary row W_i=c implies the two complementary
triple masses coincide: independent physical equality, not a symmetry
assumption. Thus the corresponding chiral polarization has one mass. -/
lemma actual_complement_mass(t:Vec)(e:Equiv.Perm Axis)(c:ℝ)(stat:∀i,W t i=c):
 mass t e=2*sJ (sqT t) e-(sJ t e)^2:=by
 have A:=stat (e 0);have B:=stat (e 1);have C:=stat (e 2);have D:=stat (e 3);have E:=stat (e 4);have F:=stat (e 5)
 unfold W at A B C D E F;rw [actual_trace_split t e] at A B C D E F
 unfold mass sI sJ sqT at *
 linear_combination A+B+C-D-E-F
lemma actual_round_mass(e:Equiv.Perm Axis):mass (fun _=>1) e= -3:=by norm_num [mass,sI,sqT]
def so5(a:ℝ)(i:Axis):ℝ:=if i=0 then 3*a else a
lemma actual_SO5_mass(a:ℝ)(e:Equiv.Perm Axis):mass (so5 a) e= -3*a^2:=by
 have h01:e 0≠e 1:=fun h=>(by decide : (0:Axis)≠1) (e.injective h)
 have h02:e 0≠e 2:=fun h=>(by decide : (0:Axis)≠2) (e.injective h)
 have h12:e 1≠e 2:=fun h=>(by decide : (1:Axis)≠2) (e.injective h)
 by_cases p:e 0=0 <;>by_cases q:e 1=0 <;>by_cases r0:e 2=0 <;>
 simp [mass,sI,sqT,so5,p,q,r0] <;> first | exact False.elim (h01 (p.trans q.symm)) | exact False.elim (h02 (p.trans r0.symm)) | exact False.elim (h12 (q.trans r0.symm)) | ring
#print axioms actual_dH
#print axioms actual_residual
#print axioms actual_stationary_wedge
#print axioms actual_eps_weight
#print axioms actual_complement_mass
#print axioms actual_round_mass
#print axioms actual_SO5_mass
end AdS5CFT4.Moduli.ChiralStaticAmbient
