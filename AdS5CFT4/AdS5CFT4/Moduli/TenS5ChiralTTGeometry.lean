import AdS5CFT4.Moduli.TenS5TensorChiralSource
import Mathlib.Analysis.Calculus.Deriv.Pow
noncomputable section
namespace AdS5CFT4.Moduli.ChiralTTGeometry
open Finset
open AdS5CFT4.Moduli.TensorChiralSource (Slot6 Coeff star6 sgn6)
open scoped BigOperators
abbrev Axis:=Fin 6
abbrev Vec:=Axis→ℝ
def delta(i j:Axis):ℝ:=if i=j then 1 else 0
def axis(a:Axis):Vec:=fun i=>delta a i
def eps(a b c i j k:Axis):ℝ:=delta a i*(delta b j*delta c k-delta b k*delta c j)-delta a j*(delta b i*delta c k-delta b k*delta c i)+delta a k*(delta b i*delta c j-delta b j*delta c i)
def CR(i j k:Axis):ℝ:=eps 0 1 2 i j k
def CI(i j k:Axis):ℝ:= -eps 3 4 5 i j k
def S0:Slot6:={0,1,2}
def S1:Slot6:={3,4,5}
def O:Coeff:=fun J=>if J=S0 then 1 else if J=S1 then -Complex.I else 0
lemma actual_chirality(J:Slot6):star6 O J=Complex.I*O J:=by
 have E:S0ᶜ=S1:=by decide
 have F:S1ᶜ=S0:=by decide
 have h:S0≠S1:=by decide
 have a:sgn6 S1 S0= -1:=by decide
 have b:sgn6 S0 S1=1:=by decide
 by_cases J0:J=S0
 · rw [J0];simp [star6,O,E,a,h,Ne.symm h]
 · by_cases J1:J=S1
   · rw [J1];simp [star6,O,F,b,h,Ne.symm h,Complex.I_sq]
   · have c:Jᶜ≠S0:=by intro q;apply J1;have R:=congrArg (fun S:Slot6=>Sᶜ) q;rw [compl_compl,E] at R;exact R
     have d:Jᶜ≠S1:=by intro q;apply J0;have R:=congrArg (fun S:Slot6=>Sᶜ) q;rw [compl_compl,F] at R;exact R
     simp [star6,O,J0,J1,c,d]
def wr(y:Vec)(i j:Axis):ℝ:=∑a:Axis,y a*CR a i j
def wi(y:Vec)(i j:Axis):ℝ:=∑a:Axis,y a*CI a i j
def S(y:Vec)(i j:Axis):ℝ:=∑k:Axis,(wr y i k*wr y j k+wi y i k*wi y j k)
def same(i j:Axis):Prop:=(i.val<3↔j.val<3)
instance (i j:Axis):Decidable (same i j):=by unfold same;infer_instance
def blockSq(y:Vec)(i:Axis):ℝ:=if i.val<3 then y 0^2+y 1^2+y 2^2 else y 3^2+y 4^2+y 5^2
def blockDot(y v:Vec)(i:Axis):ℝ:=if i.val<3 then y 0*v 0+y 1*v 1+y 2*v 2 else y 3*v 3+y 4*v 4+y 5*v 5
def Sread(y:Vec)(i j:Axis):ℝ:=if same i j then delta i j*blockSq y i-y i*y j else 0
lemma actual_gram(y:Vec)(i j:Axis):S y i j=Sread y i j:=by
 fin_cases i <;>fin_cases j <;>norm_num [S,wr,wi,CR,CI,eps,delta,Sread,same,blockSq,Fin.sum_univ_succ] <;>ring
lemma actual_trace(y:Vec):(∑i:Axis,S y i i)=2*(∑i:Axis,y i^2):=by
 simp_rw [actual_gram];norm_num [Sread,same,delta,blockSq,Fin.sum_univ_succ] <;>ring
lemma actual_tangent(y:Vec)(j:Axis):(∑i:Axis,y i*S y i j)=0:=by
 simp_rw [actual_gram];fin_cases j <;>norm_num [Sread,same,delta,blockSq,Fin.sum_univ_succ] <;>ring
lemma actual_symm(y:Vec)(i j:Axis):S y i j=S y j i:=by unfold S;apply sum_congr rfl;intro a _;ring
def polar(y v:Vec)(i j:Axis):ℝ:=if same i j then 2*delta i j*blockDot y v i-y i*v j-v i*y j else 0
lemma actual_path(y v:Vec)(i j:Axis)(t:ℝ):S (fun a=>y a+t*v a) i j=S y i j+t*polar y v i j+t^2*S v i j:=by
 simp_rw [actual_gram];unfold Sread polar
 by_cases h:same i j <;>by_cases k:i.val<3 <;>simp [h,k,blockSq,blockDot] <;>ring
lemma actual_deriv(y v:Vec)(i j:Axis)(t:ℝ):deriv (fun x=>S (fun a=>y a+x*v a) i j) t=polar y v i j+2*t*S v i j:=by
 have E:(fun x=>S (fun a=>y a+x*v a) i j)=(fun x=>S y i j+x*polar y v i j+x^2*S v i j):=funext fun x=>actual_path y v i j x
 rw [E]
 have H:=((((hasDerivAt_id' t).mul_const (polar y v i j)).const_add (S y i j)).add ((hasDerivAt_pow 2 t).mul_const (S v i j)))
 convert H.deriv using 1 <;>norm_num <;>ring
lemma actual_second(y v:Vec)(i j:Axis)(t:ℝ):deriv (fun x=>deriv (fun z=>S (fun a=>y a+z*v a) i j) x) t=2*S v i j:=by
 have E:(fun x=>deriv (fun z=>S (fun a=>y a+z*v a) i j) x)=(fun x=>polar y v i j+2*x*S v i j):=funext fun x=>actual_deriv y v i j x
 rw [E]
 have H:=((((hasDerivAt_id' t).const_mul 2).mul_const (S v i j)).const_add (polar y v i j))
 convert H.deriv using 1 <;>norm_num <;>ring
lemma actual_divergence(y:Vec)(j:Axis):(∑a:Axis,deriv (fun t=>S (fun i=>y i+t*axis a i) a j) 0)= -2*y j:=by
 simp_rw [actual_deriv];fin_cases j <;>norm_num [polar,blockDot,same,axis,delta,Fin.sum_univ_succ] <;>ring
lemma actual_flat_lap(y:Vec)(i j:Axis):(∑a:Axis,deriv (fun t=>deriv (fun x=>S (fun k=>y k+x*axis a k) i j) t) 0)=4*delta i j:=by
 simp_rw [actual_second,actual_gram];fin_cases i <;>fin_cases j <;>norm_num [Sread,blockSq,same,axis,delta,Fin.sum_univ_succ]
lemma actual_Euler_homogeneous(y:Vec)(i j:Axis):polar y y i j=2*S y i j:=by
 rw [actual_gram];unfold Sread polar;by_cases h:same i j <;>by_cases k:i.val<3 <;>simp [h,k,blockSq,blockDot] <;>ring
def P(y:Vec)(i j:Axis):ℝ:=delta i j-y i*y j
def H(y:Vec)(i j:Axis):ℝ:=S y i j-(2/5)*P y i j
lemma actual_normal_projection(y:Vec)(hy:(∑i:Axis,y i^2)=1)(j:Axis):(∑i:Axis,y i*P y i j)=0:=by
 unfold P
 simp_rw [mul_sub,sum_sub_distrib]
 have A:(∑i:Axis,y i*delta i j)=y j:=by simp [delta,mul_ite]
 have B:(∑i:Axis,y i*(y i*y j))=y j*(∑i:Axis,y i^2):=by rw [mul_sum];apply sum_congr rfl;intro i _;ring
 rw [A,B,hy];ring
lemma actual_TT_trace(y:Vec)(hy:(∑i:Axis,y i^2)=1):(∑i:Axis,H y i i)=0:=by
 unfold H;simp_rw [sum_sub_distrib,←mul_sum,actual_trace,hy]
 have E:(∑i:Axis,P y i i)=5:=by unfold P;norm_num [delta,Fin.sum_univ_succ] at *;linarith
 rw [E];norm_num
lemma actual_TT_tangent(y:Vec)(hy:(∑i:Axis,y i^2)=1)(j:Axis):(∑i:Axis,y i*H y i j)=0:=by
 have E(i:Axis):y i*H y i j=y i*S y i j-(2/5)*(y i*P y i j):=by unfold H;ring
 simp_rw [E,sum_sub_distrib,←mul_sum,actual_tangent,actual_normal_projection y hy j];ring
-- Sphere projected connection/rough-Lap identity external geometric input:
-- homogeneous quadratic tangent rank-two S has rough Lap 4P−10S, div tangent zero.
lemma actual_rough_eigen_read(y:Vec)(i j:Axis):4*P y i j-10*S y i j= -10*H y i j:=by unfold H;ring
lemma actual_TT_witness:H (axis 0) 1 1=3/5 ∧ H (axis 0) 3 3= -2/5:=by
 constructor <;>norm_num [H,actual_gram,P,Sread,same,blockSq,axis,delta]
#print axioms actual_chirality
#print axioms actual_gram
#print axioms actual_trace
#print axioms actual_tangent
#print axioms actual_deriv
#print axioms actual_second
#print axioms actual_divergence
#print axioms actual_flat_lap
#print axioms actual_Euler_homogeneous
#print axioms actual_TT_trace
#print axioms actual_TT_tangent
#print axioms actual_rough_eigen_read
#print axioms actual_TT_witness
end AdS5CFT4.Moduli.ChiralTTGeometry
