import AdS5CFT4.Moduli.TenS5ChiralTTGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.ChiralMixedGaugeCurrent
open Finset Real AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators
/-- Round S5, g=L=1, actual Ω=e012−i e345 and K03 with K(y)_0=y3,
K(y)_3=−y0. Rotation pullback Ω(t)=cos(t)Ω+sin(t)Ψ and
Ψ=e312+i e045. Standard ambient exterior/rotation pullback inputs.
Selected scalar-only quadratic jet, gauge A=F=0 at point, dF allowed.
BHS 1506.01385 Eqs5.18,5.19,5.26,5.28,5.51: internal C4 angular jet
constant at this order and no independent (1,3) potential on this
pure-scalar path; geometric source input, not full E6 proof. -/
def dr(i j k:Axis):ℝ:=eps 3 1 2 i j k
def di(i j k:Axis):ℝ:=eps 0 4 5 i j k
def RR(t:ℝ)(i j k:Axis):ℝ:=cos t*CR i j k+sin t*dr i j k
def II(t:ℝ)(i j k:Axis):ℝ:=cos t*CI i j k+sin t*di i j k
lemma actual_rotation(i j k:Axis):
 HasDerivAt (fun t=>RR t i j k) (dr i j k) 0 ∧
 HasDerivAt (fun t=>II t i j k) (di i j k) 0:=by
 constructor
 · apply (((hasDerivAt_cos (0:ℝ)).mul_const (CR i j k)).add ((hasDerivAt_sin 0).mul_const (dr i j k))).congr_deriv;simp
 · apply (((hasDerivAt_cos (0:ℝ)).mul_const (CI i j k)).add ((hasDerivAt_sin 0).mul_const (di i j k))).congr_deriv;simp
def r(y:Vec):Axis→Axis→ℝ:=![![0,y 2,-y 1,0,0,0],![-y 2,0,y 0,0,0,0],![y 1,-y 0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def i(y:Vec):Axis→Axis→ℝ:=![![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,-y 5,y 4],![0,0,0,y 5,0,-y 3],![0,0,0,-y 4,y 3,0]]
def p(y:Vec):Axis→Axis→ℝ:=![![0,0,0,0,0,0],![0,0,y 3,-y 2,0,0],![0,-y 3,0,y 1,0,0],![0,y 2,-y 1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def q(y:Vec):Axis→Axis→ℝ:=![![0,0,0,0,y 5,-y 4],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![-y 5,0,0,0,0,y 0],![y 4,0,0,0,-y 0,0]]
lemma actual_radial(y:Vec)(a b:Axis):
 wr y a b=r y a b ∧ wi y a b=i y a b ∧
 (∑k:Axis,y k*dr k a b)=p y a b ∧ (∑k:Axis,y k*di k a b)=q y a b:=by
 fin_cases a <;>fin_cases b <;>norm_num [wr,wi,CR,CI,dr,di,eps,delta,r,i,p,q,Fin.sum_univ_succ]
lemma actual_tangent(y:Vec)(b:Axis):
 (∑a:Axis,y a*p y a b)=0 ∧ (∑a:Axis,y a*q y a b)=0:=by
 fin_cases b <;>norm_num [p,q,Fin.sum_univ_succ] <;>ring
def lam(y:Vec):Vec:=![y 3,0,0,-y 0,0,0]
def rawMixed(y:Vec)(m:Axis):ℝ:=(3/4)*∑a:Axis,∑b:Axis,(p y a b*CR m a b+q y a b*CI m a b)
lemma actual_G3mixed(y:Vec)(m:Axis):rawMixed y m=(3/2)*lam y m:=by
 fin_cases m <;>norm_num [rawMixed,p,q,CR,CI,eps,delta,lam,Fin.sum_univ_succ] <;>ring
def wedge4(A B:Axis→Axis→ℝ)(a b c d:Axis):ℝ:= A a b*B c d-A a c*B b d+A a d*B b c+A b c*B a d-A b d*B a c+A c d*B a b
def cs(y:Vec)(a b c d:Axis):ℝ:=(wedge4 (r y) (q y) a b c d-wedge4 (i y) (p y) a b c d)/2
/-- Actual Euclidean ambient *6 F4 table; complement signs
(-1)^(a+b-1) for ascending pair a<b, standard orientation input. -/
def dual(y:Vec):Axis→Axis→ℝ:=
 let c:=cs y
 ![![0,c 2 3 4 5,-c 1 3 4 5,c 1 2 4 5,-c 1 2 3 5,c 1 2 3 4],
 ![-c 2 3 4 5,0,c 0 3 4 5,-c 0 2 4 5,c 0 2 3 5,-c 0 2 3 4],
 ![c 1 3 4 5,-c 0 3 4 5,0,c 0 1 4 5,-c 0 1 3 5,c 0 1 3 4],
 ![-c 1 2 4 5,c 0 2 4 5,-c 0 1 4 5,0,c 0 1 2 5,-c 0 1 2 4],
 ![c 1 2 3 5,-c 0 2 3 5,c 0 1 3 5,-c 0 1 2 5,0,c 0 1 2 3],
 ![-c 1 2 3 4,c 0 2 3 4,-c 0 1 3 4,c 0 1 2 4,-c 0 1 2 3,0]]
lemma actual_ambient_dual(y:Vec)(a b:Axis):dual y a b= -(y a*lam y b-y b*lam y a)/2:=by
 fin_cases a <;>fin_cases b <;>norm_num [dual,cs,wedge4,r,i,p,q,lam] <;>ring
lemma actual_sphere_CS(y:Vec)(hy:(∑a:Axis,y a^2)=1)(b:Axis):
 (∑a:Axis,y a*dual y a b)= -lam y b/2:=by
 simp_rw [actual_ambient_dual]
 fin_cases b <;>norm_num [lam,Fin.sum_univ_succ] at *
 all_goals first | (solve | ring) | linear_combination -(y 3/2)*hy | linear_combination (y 0/2)*hy
namespace F5
abbrev Ix:=Fin 10
abbrev Slot:=Finset Ix
def volE:Slot:={0,1,2,3,4}
def volS:Slot:={5,6,7,8,9}
def mix14:Slot:={1,6,7,8,9}
def mix41:Slot:={0,2,3,4,5}
def extRest:Slot:={0,2,3,4}
def intRest:Slot:={6,7,8,9}
def coeff(k:ℝ)(J:Slot):ℝ:=if J=volE then -4 else if J=volS then 4 else if J=mix14 then k else if J=mix41 then -k else 0
def contract(k:ℝ)(a:Ix)(J:Slot):ℝ:=if a∈J then 0 else (-1:ℝ)^((J.filter fun b=>b<a).card)*coeff k (insert a J)
def lor(J:Slot):ℝ:=if (0:Ix)∈J then -1 else 1
def product(k:ℝ)(J:Slot):ℝ:=lor J*contract k 1 J*contract k 5 J
-- Actual product star on spatial dx1 and int5 uses *E dx1=-dx0234.
lemma actual_pairs(k:ℝ):product k extRest=4*k ∧ product k intRest=4*k:=by
 have E1:insert (1:Ix) extRest=volE:=by decide
 have E5:insert (5:Ix) extRest=mix41:=by decide
 have I1:insert (1:Ix) intRest=mix14:=by decide
 have I5:insert (5:Ix) intRest=volS:=by decide
 have CE1:(extRest.filter (fun b=>b<(1:Ix))).card=1:=by decide
 have CE5:(extRest.filter (fun b=>b<(5:Ix))).card=4:=by decide
 have CI1:(intRest.filter (fun b=>b<(1:Ix))).card=0:=by decide
 have CI5:(intRest.filter (fun b=>b<(5:Ix))).card=0:=by decide
 have CEq1:(extRest.filter (fun b=>b=(0:Ix))).card=1:=by decide
 have CIq1:(intRest.filter (fun b=>b=(0:Ix))).card=0:=by decide
 have e1:(1:Ix)∉extRest:=by decide
 have e5:(5:Ix)∉extRest:=by decide
 have i1:(1:Ix)∉intRest:=by decide
 have i5:(5:Ix)∉intRest:=by decide
 have le:(0:Ix)∈extRest:=by decide
 have li:(0:Ix)∉intRest:=by decide
 have a:mix41≠volE:=by decide
 have b:mix41≠volS:=by decide
 have c:mix41≠mix14:=by decide
 have d:mix14≠volE:=by decide
 have e:mix14≠volS:=by decide
 have f:volS≠volE:=by decide
 constructor <;>simp [product,lor,contract,E1,E5,I1,I5,CE1,CE5,CI1,CI5,CEq1,CIq1,e1,e5,i1,i5,le,li,coeff,a,b,c,d,e,f] <;>ring
def stress(k:ℝ):ℝ:=(product k extRest+product k intRest)/4
lemma actual_stress(k:ℝ):stress k=2*k:=by
 obtain ⟨E,I⟩:=actual_pairs k;unfold stress;rw [E,I];ring
end F5
/-- Actual quadratic mixed source. Metric induced by rotated Ω has
TT+constant trace (previous checked geometry), so its derivative mixed
Ricci gives zero; standard KK Ricci row −(divF)/2 K♭ is geometric input. -/
def residual(y:Vec)(m:Axis)(x d df:ℝ):ℝ:= -df/2*lam y m-x^2*d*rawMixed y m-x^2*d*F5.stress (∑a:Axis,y a*dual y a m)
theorem actual_mixed_YM(y:Vec)(hy:(∑a:Axis,y a^2)=1)(m:Axis)(x d df:ℝ):
 residual y m x d df= -(df+x^2*d)/2*lam y m:=by
 unfold residual;rw [actual_G3mixed,actual_sphere_CS y hy,F5.actual_stress];ring
def psiNorm(y:Vec):ℝ:=∑a:Axis,∑b:Axis,((p y a b)^2+(q y a b)^2)
lemma actual_psi_norm(y:Vec)(hy:(∑a:Axis,y a^2)=1):psiNorm y=2:=by
 unfold psiNorm;norm_num [p,q,Fin.sum_univ_succ] at *;linear_combination 2*hy
/-- Original canonical five-dimensional kinetic, selected spacelike
hard rotation derivative x(d−s)Ψ in physical gauge pair s. -/
def kin(y:Vec)(x d s:ℝ):ℝ:= -(x^2*(d-s)^2)*psiNorm y/4
theorem actual_gauge_variation(y:Vec)(hy:(∑a:Axis,y a^2)=1)(x d:ℝ):HasDerivAt (kin y x d) (x^2*d) 0:=by
 rw [show kin y x d=(fun s=> -(x^2/2)*(d-s)^2) by funext s;unfold kin;rw [actual_psi_norm y hy];ring]
 apply ((((hasDerivAt_id' (0:ℝ)).const_sub d).fun_pow 2).const_mul (-(x^2/2))).congr_deriv
 norm_num <;>ring
theorem actual_all_angles(x d df:ℝ):
 (∀y:Vec,(∑a:Axis,y a^2)=1→∀m:Axis,residual y m x d df=0)↔df+x^2*d=0:=by
 constructor
 · intro H
   have U:(∑a:Axis,axis 0 a^2)=1:=by norm_num [axis,delta,Fin.sum_univ_succ]
   have Z:=H (axis 0) U 3
   rw [actual_mixed_YM _ U] at Z
   norm_num [lam,axis,delta] at Z;linarith
 · intro H y U m;rw [actual_mixed_YM y U,H];ring
#print axioms actual_rotation
#print axioms actual_radial
#print axioms actual_tangent
#print axioms actual_G3mixed
#print axioms actual_ambient_dual
#print axioms actual_sphere_CS
#print axioms F5.actual_pairs
#print axioms actual_mixed_YM
#print axioms actual_psi_norm
#print axioms actual_gauge_variation
#print axioms actual_all_angles
end AdS5CFT4.Moduli.ChiralMixedGaugeCurrent
