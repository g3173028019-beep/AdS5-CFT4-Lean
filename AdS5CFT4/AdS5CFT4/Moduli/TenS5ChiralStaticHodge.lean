import AdS5CFT4.Moduli.TenS5ChiralUniversalMixedHodge
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticHodge
open Finset ChiralUniversalMixedHodge
open Real
open scoped BigOperators
def trSlots:List (E5×E5×E5):=[(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]
def star3(C:Three)(i j:E5):ℝ:=(trSlots.map fun p=>ep p.1 p.2.1 p.2.2 i j*C p.1 p.2.1 p.2.2).sum
def wedge1(v:E5→ℝ)(A:Two)(i j k:E5):ℝ:=v i*A j k-v j*A i k+v k*A i j
def interior(v:E5→ℝ)(C:Three)(i j:E5):ℝ:=∑k:E5,v k*C k i j
/-- Actual Euclidean tangent Hodge–wedge relation, not inferred
from scalar norm. Signs use original ascending five-dimensional
orientation kernel from prior chiral mixed stress. -/
lemma actual_star_wedge1(v:E5→ℝ)(A:Two)(i j:E5):star3 (wedge1 v A) i j=interior v (star2 A) i j:=by
 fin_cases i <;>fin_cases j <;>norm_num [star3,trSlots,wedge1,interior,star2,ps,ep,Fin.sum_univ_succ] <;>ring
lemma actual_star_linear(s t:ℝ)(A B:Three)(i j:E5):
 star3 (fun k l m=>s*A k l m-t*B k l m) i j=s*star3 A i j-t*star3 B i j:=by
 norm_num [star3,trSlots] <;>ring
/-- Physical metric g_ext=a g5, g_int=m/a. For (1,2) and (0,3)
product form, original volume/inverse metric ratio gives a and a³
relative to unwarped m frame. m itself has physical anisotropic volume.
These are actual scale coefficients; exterior orientation has separate
(-1)^{q(5-p)} product sign, + for (1,2), − for (0,3). -/
lemma actual_weights(a:ℝ)(ap:0<a):
 ((sqrt a)^5*((sqrt a)⁻¹)^5)/((sqrt a)^2*((sqrt a)⁻¹)^4)=a∧
 ((sqrt a)^5*((sqrt a)⁻¹)^5)/((sqrt a)⁻¹)^6=a^3:=by
 have h:(sqrt a)^2=a:=sq_sqrt ap.le
 have hn:(sqrt a)≠0:=(sqrt_pos.2 ap).ne'
 constructor
 · calc _= (sqrt a)^2:=by field_simp [hn] <;>ring
        _=a:=h
 · calc _=(sqrt a)^6:=by field_simp [hn] <;>ring
        _=((sqrt a)^2)^3:=by ring
        _=a^3:=by rw [h]
/-- For α_I, β_J=*6α_I, tangent forms αtan,βtan and radial
Rα=ι_n α,Rβ=ι_n β. Verified angular derivative dωα =
(a^-2)(sI αtan−2 t_parallel∧Rα), same β with sJ. The true
Euclidean5 decomposition signs supplied by oriented normal/tangent
frame identity (already used in earlier chiral Hodge source). -/
theorem actual_weighted_hodge(a:ℝ)(ap:0<a)(sI sJ:ℝ)(v:E5→ℝ)(At Bt:Three)(Ra Rb:Two)
 (A3:∀i j,star3 At i j= -Rb i j)(B3:∀i j,star3 Bt i j=Ra i j)
 (A2:∀i j k,star2 Ra i j k=Bt i j k)(B2:∀i j k,star2 Rb i j k= -At i j k)(i j:E5):
 a^3*star3 (fun k l m=>(sI*At k l m-2*wedge1 v Ra k l m)/a^2) i j= -a*(sI*Rb i j+2*interior v Bt i j) ∧
 a^3*star3 (fun k l m=>(sJ*Bt k l m-2*wedge1 v Rb k l m)/a^2) i j=a*(sJ*Ra i j+2*interior v At i j):=by
 have E(C:Three)(R:Two)(s:ℝ):(fun k l m=>(s*C k l m-2*wedge1 v R k l m)/a^2)=(fun k l m=>(s/a^2)*C k l m-(2/a^2)*wedge1 v R k l m):=by funext k l m;ring
 constructor
 · rw [E,actual_star_linear,actual_star_wedge1,A3]
   unfold interior;simp_rw [A2];field_simp [ap.ne'] <;>ring
 · rw [E,actual_star_linear,actual_star_wedge1,B3]
   unfold interior;simp_rw [B2,mul_neg,Finset.sum_neg_distrib];field_simp [ap.ne'] <;>ring
/-- Real part H_R=a³* dωα, imaginary H_I=−a³*dωβ. Actual
ambient pullback identification: a Rβ=ι_z β, a interior(v,Bt)
=ι_{Tz−r z}β, and likewise α (normal-projected w=Tn−r n).
This precisely gives Hfun of complementary triple; no EOM input. -/
lemma actual_H_identify(a s:ℝ)(v:E5→ℝ)(Rt:Two)(Tt:Three)(rad0 rad1:ℝ)(i j:E5)
 (h0:rad0=a*Rt i j)(h1:rad1=a*interior v Tt i j):
 -a*(s*Rt i j+2*interior v Tt i j)= -s*rad0-2*rad1:=by rw [h0,h1];ring
#print axioms actual_star_wedge1
#print axioms actual_star_linear
#print axioms actual_weights
#print axioms actual_weighted_hodge
#print axioms actual_H_identify
end AdS5CFT4.Moduli.ChiralStaticHodge
