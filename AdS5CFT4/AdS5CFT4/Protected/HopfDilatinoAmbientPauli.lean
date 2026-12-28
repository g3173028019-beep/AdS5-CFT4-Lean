import AdS5CFT4.SUSY.SchurS5Slash
noncomputable section
namespace AdS5CFT4.Protected.HopfAmbient
open AdS5CFT4.SUSY.SphereSpin Matrix Finset
open scoped Classical BigOperators
local notation "inn" => AdS5CFT4.SUSY.SphereSpin.inner
def J (x:Vec):Vec:=![-x 1,x 0,-x 3,x 2,-x 5,x 4]
def mate:Fin 6→Fin 6:=![1,0,3,2,5,4]
def orient:Fin 6→ℂ:=![1,-1,1,-1,1,-1]
def C:Mat6:=γ 0*γ 1+γ 2*γ 3+γ 4*γ 5
def T (x:Vec):Mat6:=Complex.I • (slash x*slash (J x))
def hor (x:Vec):Mat6:=C+Complex.I • T x
def R (x:Vec):Mat6:=(Complex.I/4) • T x+(1/8:ℂ) • (hor x*T x-hor x)
lemma Jsq (x:Vec):J (J x)=-x:=by funext i;fin_cases i <;>simp [J]
lemma Jorth (x:Vec):inn x (J x)=0:=by simp [AdS5CFT4.SUSY.SphereSpin.inner,J,Fin.sum_univ_six];ring
lemma Jnorm (x:Vec):inn (J x) (J x)=inn x x:=by simp [AdS5CFT4.SUSY.SphereSpin.inner,J,Fin.sum_univ_six];ring
lemma innerSym (u v:Vec):inn u v=inn v u:=by simp [AdS5CFT4.SUSY.SphereSpin.inner,mul_comm]
lemma gammaAnti (a b:Fin 6)(h:a≠b):γ a*γ b= -(γ b*γ a):=by
 have E:=cliff a b;rw [if_neg h] at E;exact eq_neg_of_add_eq_zero_left E
lemma slashJ (x:Vec):slash (J x)=∑i:Fin 6,x i • (orient i • γ (mate i)):=by
 simp [slash,J,mate,orient,Fin.sum_univ_six,smul_smul,neg_smul] <;>module
lemma sum_pair:∑i:Fin 6,γ i*(orient i • γ (mate i))=(2:ℂ) • C:=by
 rw [Fin.sum_univ_six]
 change γ 0*((1:ℂ)•γ 1) + γ 1*((-1:ℂ)•γ 0) + γ 2*((1:ℂ)•γ 3) + γ 3*((-1:ℂ)•γ 2) + γ 4*((1:ℂ)•γ 5) + γ 5*((-1:ℂ)•γ 4)=_
 simp only [one_smul,neg_one_smul,mul_neg]
 rw [gammaAnti 1 0 (by decide),gammaAnti 3 2 (by decide),gammaAnti 5 4 (by decide)]
 unfold C;module
lemma comm_pair (a b i:Fin 6):γ a*γ b*γ i-γ i*(γ a*γ b)=(if b=i then (2:ℂ) • γ a else 0)-(if i=a then (2:ℂ) • γ b else 0):=by
 calc _=γ a*(γ b*γ i+γ i*γ b)-(γ i*γ a+γ a*γ i)*γ b:=by noncomm_ring
      _=_:=by rw [cliff b i,cliff i a];split_ifs <;>simp [mul_smul_comm,smul_mul_assoc]
lemma comm_axis (i:Fin 6):C*γ i-γ i*C=(-2:ℂ) • (orient i • γ (mate i)):=by
 calc _=(γ 0*γ 1*γ i-γ i*(γ 0*γ 1))+(γ 2*γ 3*γ i-γ i*(γ 2*γ 3))+(γ 4*γ 5*γ i-γ i*(γ 4*γ 5)):=by unfold C;noncomm_ring
      _=_:=by rw [comm_pair,comm_pair,comm_pair];fin_cases i <;>norm_num [mate,orient,smul_smul] <;>module
lemma comm_slash (x:Vec):C*slash x-slash x*C=(-2:ℂ) • slash (J x):=by
 rw [slashJ,Finset.smul_sum];unfold slash
 rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 simp only [mul_smul_comm,smul_mul_assoc,←smul_sub,comm_axis,smul_smul]
 apply sum_congr rfl;intro i _;apply congrArg (fun c:ℂ => c • γ (mate i));ring
lemma slashUnit (x:Vec)(h:inn x x=1):slash x*slash x=1:=by rw [square_symbol,h,one_smul]
lemma slashAnti (u v:Vec)(h:inn u v=0):slash u*slash v= -(slash v*slash u):=by have E:=cliff_symbol u v;rw [h,mul_zero,zero_smul] at E;exact eq_neg_of_add_eq_zero_left E
lemma expanded_pair (x:Vec):slash x*slash (J x)=∑i:Fin 6,∑j:Fin 6,(x i*x j) • (γ i*(orient j • γ (mate j))):=by
 rw [slashJ];unfold slash
 simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
 simp_rw [Finset.smul_sum,smul_smul]
 rw [Finset.sum_comm]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply congrArg (fun c:ℂ=>c • (γ i*γ (mate j)));ring
/-- Ambient Kähler 2-form Clifford contraction with true complete
adapted real frame, completeness explicitly supplied. -/
theorem frame_sum (f:Fin 6→Vec)(H:∀i j:Fin 6,(∑a:Fin 6,f a i*f a j)=if i=j then (1:ℂ) else 0):(∑a:Fin 6,slash (f a)*slash (J (f a)))=(2:ℂ) • C:=by
 simp_rw [expanded_pair]
 rw [Finset.sum_comm]
 calc _=∑i:Fin 6,∑j:Fin 6,(∑a:Fin 6,f a i*f a j) • (γ i*(orient j • γ (mate j))):=by
          apply sum_congr rfl;intro i _;rw [Finset.sum_comm];simp_rw [Finset.sum_smul]
      _=_:=by
        simp_rw [H,ite_smul,one_smul,zero_smul]
        have D(i:Fin 6):(∑j:Fin 6,if i=j then γ i*(orient j • γ (mate j)) else 0)=γ i*(orient i • γ (mate i)):=by simp [eq_comm]
        simp_rw [D]
        exact sum_pair
lemma frame_pair (x:Vec):slash x*slash (J x)+slash (J x)*slash (J (J x))=(2:ℂ) • (slash x*slash (J x)):=by
 rw [Jsq,show -(x:Vec)=(-1:ℂ) • x by simp,slash_smul,neg_one_smul,mul_neg,slashAnti (J x) x (by rw [innerSym,Jorth]),neg_neg,two_smul]
lemma six_pair_sum {A:Type*}[AddCommMonoid A](v:Fin 6→A):
 (∑i:Fin 6,v i)=(v 0+v 1)+(v 2+v 3)+(v 4+v 5):=by rw [Fin.sum_univ_six];abel
lemma hor_read(f:Fin 6→Vec)(H:∀i j:Fin 6,(∑a:Fin 6,f a i*f a j)=if i=j then (1:ℂ) else 0)(h1:f 1=J (f 0))(h3:f 3=J (f 2))(h5:f 5=J (f 4)):
 hor (f 0)=slash (f 2)*slash (f 3)+slash (f 4)*slash (f 5):=by
 let K:Fin 6→Mat6:=fun a=>slash (f a)*slash (J (f a))
 have E:(K 0+K 1)+(K 2+K 3)+(K 4+K 5)=(2:ℂ) • C:=
   (six_pair_sum K).symm.trans (frame_sum f H)
 have P01:K 0+K 1=(2:ℂ) • K 0:=by
   change slash (f 0)*slash (J (f 0))+slash (f 1)*slash (J (f 1))=_
   rw [h1];exact frame_pair (f 0)
 have P23:K 2+K 3=(2:ℂ) • K 2:=by
   change slash (f 2)*slash (J (f 2))+slash (f 3)*slash (J (f 3))=_
   rw [h3];exact frame_pair (f 2)
 have P45:K 4+K 5=(2:ℂ) • K 4:=by
   change slash (f 4)*slash (J (f 4))+slash (f 5)*slash (J (f 5))=_
   rw [h5];exact frame_pair (f 4)
 rw [P01,P23,P45,←smul_add,←smul_add] at E
 have G:K 0+K 2+K 4=C:=smul_right_injective Mat6 (by norm_num:(2:ℂ)≠0) E
 have Q:hor (f 0)=K 2+K 4:=by
   unfold hor T;rw [smul_smul,Complex.I_mul_I,neg_one_smul]
   change C + -K 0=K 2+K 4
   rw [←G];abel
 calc _=K 2+K 4:=Q
      _=_:=by change slash (f 2)*slash (J (f 2))+slash (f 4)*slash (J (f 4))=_;rw [←h3,←h5]
def intrinsic (x u:Vec):Mat6:=Complex.I • (slash x*slash u)
lemma intrinsic_pair (x u v:Vec)(hx:inn x x=1)(hu:inn x u=0):intrinsic x u*intrinsic x v=slash u*slash v:=by
 unfold intrinsic
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
 rw [show (slash x*slash u)*(slash x*slash v)=slash x*(slash u*slash x)*slash v by noncomm_ring,slashAnti u x (by rwa [innerSym])]
 rw [mul_neg,neg_mul,neg_neg,←mul_assoc,slashUnit x hx,one_mul]
theorem actual_adapted_vertex (f:Fin 6→Vec)(H:∀i j:Fin 6,(∑a:Fin 6,f a i*f a j)=if i=j then (1:ℂ) else 0)(hx:inn (f 0) (f 0)=1)(h1:f 1=J (f 0))(h3:f 3=J (f 2))(h5:f 5=J (f 4))(h2:inn (f 0) (f 2)=0)(h4:inn (f 0) (f 4)=0):
 R (f 0)=(Complex.I/4) • intrinsic (f 0) (f 1)+(1/8:ℂ) • ((intrinsic (f 0) (f 2)*intrinsic (f 0) (f 3)+intrinsic (f 0) (f 4)*intrinsic (f 0) (f 5))*intrinsic (f 0) (f 1)-(intrinsic (f 0) (f 2)*intrinsic (f 0) (f 3)+intrinsic (f 0) (f 4)*intrinsic (f 0) (f 5))) :=by
 let A:Mat6:=intrinsic (f 0) (f 1)
 let B:Mat6:=intrinsic (f 0) (f 2)*intrinsic (f 0) (f 3)+intrinsic (f 0) (f 4)*intrinsic (f 0) (f 5)
 let F:Mat6→Mat6→Mat6:=fun a b=>(Complex.I/4) • a+(1/8:ℂ) • (b*a-b)
 have E:A=T (f 0):=by unfold A intrinsic T;rw [h1]
 have Q:B=hor (f 0):=by unfold B;rw [intrinsic_pair _ _ _ hx h2,intrinsic_pair _ _ _ hx h4];exact (hor_read f H h1 h3 h5).symm
 change F (T (f 0)) (hor (f 0))=F A B
 exact congrArg₂ F E.symm Q.symm
lemma tau_square (x:Vec)(hx:inn x x=1):T x*T x=1:=by
 change intrinsic x (J x)*intrinsic x (J x)=1
 rw [intrinsic_pair _ _ _ hx (Jorth x),slashUnit _ (by rw [Jnorm,hx])]
lemma conjT (x:Vec)(hx:inn x x=1):slash x*T x*slash x= -T x:=by
 unfold T;rw [mul_smul_comm,smul_mul_assoc]
 rw [show slash x*(slash x*slash (J x))*slash x=(slash x*slash x)*(slash (J x)*slash x) by noncomm_ring,slashUnit _ hx,one_mul,slashAnti (J x) x (by rw [innerSym,Jorth]),smul_neg]
lemma conjC (x:Vec)(hx:inn x x=1):slash x*C*slash x=C+(2*Complex.I) • T x:=by
 have H:=comm_slash x;rw [sub_eq_iff_eq_add] at H
 have E:slash x*C=C*slash x+(2:ℂ) • slash (J x):=by rw [H];module
 rw [E,add_mul,mul_assoc,slashUnit _ hx,mul_one,smul_mul_assoc,slashAnti (J x) x (by rw [innerSym,Jorth])]
 unfold T;simp [smul_smul,mul_assoc,Complex.I_mul_I] <;>module
lemma heavy_linear (x:Vec)(hx:inn x x=1):R x=(1/8:ℂ) • (Complex.I • T x+C*T x+Complex.I • (1:Mat6)-C):=by
 unfold R hor;rw [add_mul,smul_mul_assoc,tau_square x hx];module
lemma light_linear (x:Vec)(hx:inn x x=1):slash x*R x*slash x=(1/8:ℂ) • (-(C*T x)-C-(3*Complex.I) • T x-Complex.I • (1:Mat6)):=by
 have F:slash x*(C*T x)*slash x=(slash x*C*slash x)*(slash x*T x*slash x):=by
   calc _=slash x*C*1*T x*slash x:=by noncomm_ring
        _=_:=by rw [←slashUnit x hx];noncomm_ring
 rw [heavy_linear x hx,mul_smul_comm,smul_mul_assoc]
 simp only [mul_sub,sub_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,F,conjT x hx,conjC x hx,slashUnit x hx]
 simp only [mul_neg,tau_square x hx,smul_neg];module
#print axioms actual_adapted_vertex
#print axioms heavy_linear
#print axioms light_linear
end AdS5CFT4.Protected.HopfAmbient
