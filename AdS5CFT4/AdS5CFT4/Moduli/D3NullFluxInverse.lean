import AdS5CFT4.Moduli.D3BornInfeldGeometry
import AdS5CFT4.Moduli.D3ProbeQuartic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
/-! Two D3s with homogeneous constant null Abelian fields. Actual
DBI source linearization in arbitrary metric/NS variation; exact
in each null amplitude. Canonically rescaled RR source and standard
massless IIB propagators as in MagneticPair/VelocityExchange are
physical inputs. Excess charge/dilaton/axion zero. Weak commuting
W F⁴ invariant normalized by verified one-plane magnetic coefficient,
self-dual N4 quartic form (standard effective-vertex input). Not a
retarded exchange kernel for nonconstant wave profiles. -/
noncomputable section
namespace AdS5CFT4.Moduli.NullFluxExchange
open Matrix Real Polynomial Finset
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross matrix radicand scale actual_DBI_det)
open scoped Matrix BigOperators
abbrev Mat:=Matrix (Fin 4) (Fin 4) ℝ
def eta:Mat:=!![-1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1]
def jmat(e b:Vec):Mat:=!![0,-e 0,-e 1,-e 2;-e 0,0,b 2,-b 1;-e 1,-b 2,0,b 0;-e 2,b 1,-b 0,0]
def field(e b:Vec):Mat:=matrix e b-eta
def raised(e b:Vec):Mat:=jmat e b*eta
def sig(i:Fin 4):ℝ:=if i=0 then -1 else 1
def energy(e b:Vec):ℝ:=(D3BornInfeld.sq e+D3BornInfeld.sq b)/2
def stress(e b:Vec):Mat:=
 let u:=energy e b;let p:=cross e b
 !![u,-p 0,-p 1,-p 2;-p 0,u-e 0^2-b 0^2,-e 0*e 1-b 0*b 1,-e 0*e 2-b 0*b 2;
   -p 1,-e 1*e 0-b 1*b 0,u-e 1^2-b 1^2,-e 1*e 2-b 1*b 2;
   -p 2,-e 2*e 0-b 2*b 0,-e 2*e 1-b 2*b 1,u-e 2^2-b 2^2]
lemma eta_sq:eta*eta=1:=by ext i j;fin_cases i <;>fin_cases j <;>norm_num [eta,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four]
lemma actual_M(e b:Vec):matrix e b=eta*(1+jmat e b):=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [matrix,eta,jmat,Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply,Fin.sum_univ_four]
lemma actual_Jcube(e b:Vec):jmat e b*jmat e b*jmat e b=(D3BornInfeld.sq e-D3BornInfeld.sq b)•jmat e b+dot e b•jmat b (-e):=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [jmat,D3BornInfeld.sq,dot,Matrix.mul_apply,Matrix.smul_apply,Matrix.add_apply,Pi.neg_apply,smul_eq_mul,Fin.sum_univ_four] <;>ring
lemma actual_square(e b:Vec):jmat e b*jmat e b*eta= -stress e b+((D3BornInfeld.sq e-D3BornInfeld.sq b)/2)•eta:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [jmat,eta,stress,energy,D3BornInfeld.sq,dot,cross,Matrix.mul_apply,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_four] <;>ring
lemma actual_null_det(e b:Vec)(h:D3BornInfeld.sq e=D3BornInfeld.sq b)(p:dot e b=0):-(matrix e b).det=1:=by
 rw [actual_DBI_det];unfold radicand D3BornInfeld.D;rw [h,p];ring
def inv(e b:Vec):Mat:=(1-jmat e b+jmat e b*jmat e b)*eta
lemma actual_inverse(e b:Vec)(h:D3BornInfeld.sq e=D3BornInfeld.sq b)(p:dot e b=0):matrix e b*inv e b=1:=by
 rw [actual_M,inv]
 have H:(1+jmat e b)*(1-jmat e b+jmat e b*jmat e b)=1+jmat e b*jmat e b*jmat e b:=by noncomm_ring
 calc _=eta*((1+jmat e b)*(1-jmat e b+jmat e b*jmat e b))*eta:=by simp only [mul_assoc]
      _=_:=by rw [H,actual_Jcube,h,p,sub_self,zero_smul,zero_smul,add_zero,add_zero,mul_one,eta_sq]
lemma actual_inverse_split(e b:Vec)(h:D3BornInfeld.sq e=D3BornInfeld.sq b):inv e b=eta-raised e b-stress e b:=by
 unfold inv raised;rw [Matrix.add_mul,Matrix.sub_mul,one_mul,actual_square,h,sub_self,zero_div,zero_smul,add_zero];abel
#print axioms actual_Jcube
#print axioms actual_square
#print axioms actual_inverse
#print axioms actual_inverse_split
end AdS5CFT4.Moduli.NullFluxExchange
