import AdS5CFT4.SUSY.SL21FiniteWardIntertwine
/-! Original opposite supercharge on the same physical
singleton: Qbar removes the odd letter by restoring exactly
one dotted derivative. In the divided scalar convention its
coefficient is n+1. For exactly one odd occurrence the lift
is honest substitution in the auxiliary polynomial readout;
it is NOT an algebra homomorphism on the full exterior algebra. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Poly Mat Coord Ix S Z PE ic T4 T2 T22 T4_cycle T2_swap)
set_option backward.isDefEq.respectTransparency false
namespace WardSingleton
open AdS5CFT4.SUSY.Singleton
lemma sign_sq:fermSign 2 {3}*fermSign 2 {3}=1:=by
 rcases (fermSign_absent 2 {3} (by decide)).1 with H|H <;>rw [H] <;>norm_num
theorem actual_Qbar0:Qbar 0 2 (psi 0)=colState {2,3} 1:=by
 unfold psi psiOcc colState
 rw [map_smul,Qbar_basis _ _ _ _ (by decide),smul_smul,sign_sq,one_smul]
 congr 1
 apply Prod.ext
 · ext i;rcases i with i|i <;>fin_cases i<;>
    norm_num [colOcc,aStep,bStep,Finsupp.single_apply,Finsupp.add_apply]
 · decide
theorem actual_Qbar1:Qbar 0 2 (psi 1)=(2:ℂ) • ((1/2:ℂ) • colState {2,3} 2):=by
 rw [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
 unfold psi psiOcc colState
 rw [map_smul,Qbar_basis _ _ _ _ (by decide),smul_smul,sign_sq,one_smul]
 congr 1
 apply Prod.ext
 · ext i;rcases i with i|i <;>fin_cases i<;>
    norm_num [colOcc,aStep,bStep,Finsupp.single_apply,Finsupp.add_apply]
 · decide
theorem actual_psi0_gram:gram (psi 0) (psi 0)=1:=by
 have E:=Qbar_adjoint 0 2 (psi 0) (colState {2,3} 1)
 -- The adjoint relation and measured scalar norm.
 rw [actual_Qbar0,actual_Sbar_divided1,col_gram] at E
 norm_num at E
 exact E.symm
theorem actual_psi1_gram:gram (psi 1) (psi 1)=2:=by
 have E:=Qbar_adjoint 0 2 (psi 1) ((1/2:ℂ) • colState {2,3} 2)
 rw [actual_Qbar1,actual_Sbar_divided2,gram_smul_left,gram_smul_left,gram_smul_right,col_gram] at E
 norm_num [map_ofNat] at E
 exact E.symm
end WardSingleton
def dest(i:Fin 4):Fin 3:=![0,1,1,2] i
def qWeight(i:Fin 4):ℂ:=if i=3 then 2 else 1
def up(N:ℕ):Poly 4 N→+*Poly 3 N:=eval₂Hom C (fun i=>C (qWeight i.1)*X (dest i.1,i.2))
lemma upC{N:ℕ}(a:ℂ):up N (C a)=C a:=by simp [up]
lemma up_smul{N:ℕ}(a:ℂ)(P:Poly 4 N):up N (a • P)=a • up N P:=by
 simp only [MvPolynomial.smul_eq_C_mul,map_mul,upC]
lemma upZ{N:ℕ}(a:Fin 4):(Z (N:=N) a).map (up N)=qWeight a • Z (dest a):=by
 apply Matrix.ext
 intro i j
 change up N (X (a,i,j))=qWeight a • X (dest a,i,j)
 simp [up,MvPolynomial.smul_eq_C_mul]
lemma upS{N:ℕ}(a:Fin 4):(S (N:=N) a).map (up N)=qWeight a • S (dest a):=by
 unfold S
 rw [Matrix.map_sub,upZ]
 have H:up N (trace (Z a))=trace (qWeight a • Z (N:=N) (dest a)):=by rw [AddMonoidHom.map_trace,upZ]
 apply Matrix.ext
 intro i j
 simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,map_mul,map_sub,ic,upC,H,Matrix.trace_smul]
 by_cases I:i=j <;>simp [Matrix.one_apply,I,MvPolynomial.smul_eq_C_mul] <;>ring
 all_goals first | exact map_sub (up N) | exact map_add (up N) | exact map_mul (up N) | exact map_zero (up N)
lemma upT4{N:ℕ}(a b c d:Fin 4):
 up N (T4 N a b c d)=
 (qWeight a*qWeight b*qWeight c*qWeight d) • T4 N (dest a) (dest b) (dest c) (dest d):=by
 unfold T4
 rw [AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,upS,upS,upS,upS]
 simp only [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_smul]
 all_goals first | exact map_add (up N) | exact map_mul (up N) | exact map_zero (up N) | congr 1 <;>ring
lemma upT22{N:ℕ}(a b c d:Fin 4):
 up N (T22 N a b c d)=
 (qWeight a*qWeight b*qWeight c*qWeight d) • T22 N (dest a) (dest b) (dest c) (dest d):=by
 unfold T22 T2
 rw [map_mul,AddMonoidHom.map_trace,AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,upS,upS,upS,upS]
 simp only [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_smul]
 simp only [MvPolynomial.smul_eq_C_mul,map_mul]
 ring
 all_goals first | exact map_add (up N) | exact map_mul (up N) | exact map_zero (up N)
def back(N:ℕ)(p:Coord 2 N):Coord 3 N:=(ev3 p.1,p.2)
lemma up_liftB{N:ℕ}(P:Poly 2 N):up N (liftB P)=rename (back N) P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp [liftB,upC]
 | add f g hf hg=>simp only [liftB,map_add] at *;rw [hf,hg]
 | mul_X f i hf=>
  simp only [liftB,map_mul,rename_X] at *
  rw [hf]
  congr 1
  rcases i with ⟨m,p⟩
  fin_cases m <;>simp [up,be,back,ev3,dest,qWeight]
theorem actual_return_read{N:ℕ}(v:Vec N):
 up N (book v)= ∑p:Coord 2 N,rename (back N) (v p)*
       (((p.1.val+1:ℕ):ℂ) • X (src p.1,p.2)):=by
 unfold book
 simp only [map_sum,map_mul,up_liftB]
 apply Finset.sum_congr rfl
 intro p _
 congr 1
 rcases p with ⟨m,i⟩
 fin_cases m <;>norm_num [up,oe,src,dest,qWeight,MvPolynomial.smul_eq_C_mul,map_ofNat]
#print axioms WardSingleton.actual_Qbar0
#print axioms WardSingleton.actual_Qbar1
#print axioms WardSingleton.actual_psi0_gram
#print axioms WardSingleton.actual_psi1_gram
#print axioms upT4
#print axioms upT22
#print axioms actual_return_read
end AdS5CFT4.SUSY.SL21Finite
