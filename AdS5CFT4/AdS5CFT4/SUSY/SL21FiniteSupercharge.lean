import AdS5CFT4.SUSY.SL21FinitePhysicalWords
import AdS5CFT4.SUSY.SL21FiniteTraceBasis
import AdS5CFT4.SUSY.DoubletonScalarTower
/-! The actual tree-level lowering supercharge Sbar(0,2)
removes one dotted bosonic oscillator and the c2 particle
from the scalar singleton (a₀† b₀†)^n c₂†c₃†/n!. It gives
Z1→Ψ0 and Z2→Ψ1 (the undivided first derivative gaugino).
Lift to real scalar matrix entry differentiation and the
actual single-odd exterior insertion; the total derivative
number 2 on the scalar side guarantees all surviving spectators
have derivative≤1. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Poly Mat Coord Ix S Z PE E ic T4 T2 T22 cut3 cut1 δ d_T4 d_T2)
set_option backward.isDefEq.respectTransparency false
namespace WardSingleton
open AdS5CFT4.SUSY.Singleton
def psiOcc(n:ℕ):Occupation:=(colOcc n+aStep 0,{3})
def psi(n:ℕ):Fock:=fermSign 2 {3} • basis (psiOcc n)
theorem actual_Sbar_divided1:
 Sbar 0 2 (colState {2,3} 1)=psi 0:=by
 unfold Sbar colState psi psiOcc
 rw [Module.End.mul_apply,annih_basis,map_smul,fAnnih_basis_present _ _ _ (by decide)]
 norm_num [colOcc,aStep,bStep,Finsupp.single_apply,Finsupp.tsub_apply,Fin.sum_univ_four]
 all_goals congr 1
 all_goals try ring
 all_goals congr 1
 all_goals apply Prod.ext
 all_goals first | (ext i; rcases i with i|i <;>fin_cases i <;>norm_num [colOcc,aStep,bStep,Finsupp.single_apply,Finsupp.tsub_apply,Finsupp.add_apply]) | decide
theorem actual_Sbar_divided2:
 Sbar 0 2 ((1/2:ℂ) • colState {2,3} 2)=psi 1:=by
 unfold Sbar colState psi psiOcc
 rw [map_smul,Module.End.mul_apply,annih_basis,map_smul,fAnnih_basis_present _ _ _ (by decide)]
 norm_num [colOcc,aStep,bStep,Finsupp.single_apply,Finsupp.tsub_apply,Fin.sum_univ_four,smul_smul]
 all_goals congr 1
 all_goals try ring
 all_goals congr 1
 all_goals apply Prod.ext
 all_goals first | (ext i; rcases i with i|i <;>fin_cases i <;>norm_num [colOcc,aStep,bStep,Finsupp.single_apply,Finsupp.tsub_apply,Finsupp.add_apply]) | decide
end WardSingleton
def src(m:Fin 2):Fin 3:=⟨m.val+1,by omega⟩
def ev3(m:Fin 2):Fin 3:=⟨m.val,by omega⟩
def strip(N:ℕ)(q:Coord 3 N):Poly 2 N:=
 if H:q.1.val<2 then X (⟨q.1.val,H⟩,q.2) else 0
def cutB(N:ℕ):Poly 3 N→+*Poly 2 N:=
 eval₂Hom C (strip N)
def SbarVec{N:ℕ}(P:Poly 3 N):Vec N:=
 fun q=>cutB N (pderiv (src q.1,q.2) P)
def Qpoly{N:ℕ}(P:Poly 3 N):Poly 4 N:=book (SbarVec P)
lemma book_add{N:ℕ}(v w:Vec N):book (v+w)=book v+book w:=by
 simp only [book,Pi.add_apply,liftB,map_add,add_mul,Finset.sum_add_distrib]
lemma book_sub{N:ℕ}(v w:Vec N):book (v-w)=book v-book w:=by
 simp only [book,Pi.sub_apply,liftB,map_sub,sub_mul,Finset.sum_sub_distrib]
lemma book_smul{N:ℕ}(a:ℂ)(v:Vec N):book (a • v)=a • book v:=by
 simp only [book,Pi.smul_apply,liftB,MvPolynomial.smul_eq_C_mul,map_mul,rename_C,Finset.mul_sum,mul_assoc]
lemma Q_add{N:ℕ}(P R:Poly 3 N):Qpoly (P+R)=Qpoly P+Qpoly R:=by
 unfold Qpoly
 rw [←book_add]
 congr 1
 funext q
 simp [SbarVec,map_add]
lemma Q_sub{N:ℕ}(P R:Poly 3 N):Qpoly (P-R)=Qpoly P-Qpoly R:=by
 unfold Qpoly
 rw [←book_sub]
 congr 1
 funext q
 simp [SbarVec,map_sub]
lemma Q_smul{N:ℕ}(a:ℂ)(P:Poly 3 N):Qpoly (a • P)=a • Qpoly P:=by
 unfold Qpoly
 rw [←book_smul]
 congr 1
 funext q
 simp only [SbarVec,Pi.smul_apply,MvPolynomial.smul_eq_C_mul,pderiv_C_mul,map_mul,cutB,eval₂Hom_C]
lemma cutB_Z{N:ℕ}(a:Fin 2):(Z (N:=N) (ev3 a)).map (cutB N)=Z a:=by
 apply Matrix.ext
 intro i j
 change cutB N (X (ev3 a,i,j))=X (a,i,j)
 simp [cutB,strip,ev3,a.isLt]
lemma cutB_S{N:ℕ}(a:Fin 2):(S (N:=N) (ev3 a)).map (cutB N)=S a:=by
 unfold S
 rw [Matrix.map_sub,cutB_Z]
 have H:cutB N (trace (Z (ev3 a)))=trace (Z (N:=N) a):=by rw [AddMonoidHom.map_trace,cutB_Z]
 apply Matrix.ext
 intro i j
 by_cases I:i=j<;>simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,I,H,ic,show cutB N (C ((N:ℂ)⁻¹))=C ((N:ℂ)⁻¹) from by simp [cutB]]
 all_goals first | exact map_sub (cutB N) | exact map_add (cutB N) | exact map_mul (cutB N) | exact map_zero (cutB N)
lemma cutB_PE{N:ℕ}(p:Ix N):(PE (ic 3 N) p).map (cutB N)=PE (ic 2 N) p:=by
 have E0:(E p:Mat N (Poly 3 N)).map (cutB N)=E p:=by
  apply Matrix.ext;intro i j
  by_cases H:p.1=i∧p.2=j<;>simp [E,Matrix.single,H]
 have H:cutB N ((E p:Mat N (Poly 3 N)).trace)=(E p:Mat N (Poly 2 N)).trace:=by rw [AddMonoidHom.map_trace,E0]
 unfold PE
 rw [Matrix.map_sub,E0]
 apply Matrix.ext
 intro i j
 by_cases I:i=j<;>simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,I,ic,H,show cutB N (C ((N:ℂ)⁻¹))=C ((N:ℂ)⁻¹) from by simp [cutB]]
 all_goals first | exact map_sub (cutB N) | exact map_add (cutB N) | exact map_mul (cutB N) | exact map_zero (cutB N)
lemma cut3_even{N:ℕ}(p:Ix N)(a b c:Fin 2):
 cutB N (cut3 p (ev3 a) (ev3 b) (ev3 c))=
 trace (PE (ic 2 N) p*S a*S b*S c):=by
 unfold cut3
 rw [AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,cutB_PE,cutB_S,cutB_S,cutB_S]
 all_goals first | exact map_add (cutB N) | exact map_mul (cutB N) | exact map_zero (cutB N)
lemma cut1_even{N:ℕ}(p:Ix N)(a:Fin 2):
 cutB N (cut1 p (ev3 a))=trace (PE (ic 2 N) p*S a):=by
 unfold cut1
 rw [AddMonoidHom.map_trace,Matrix.map_mul,cutB_PE,cutB_S]
 all_goals first | exact map_add (cutB N) | exact map_mul (cutB N) | exact map_zero (cutB N)
lemma cutT2{N:ℕ}(a b:Fin 2):cutB N (T2 N (ev3 a) (ev3 b))=trace (S a*S b):=by
 unfold T2
 rw [AddMonoidHom.map_trace,Matrix.map_mul,cutB_S,cutB_S]
 all_goals first | exact map_add (cutB N) | exact map_mul (cutB N) | exact map_zero (cutB N)
#print axioms WardSingleton.actual_Sbar_divided1
#print axioms WardSingleton.actual_Sbar_divided2
#print axioms Q_smul
#print axioms cut3_even
end AdS5CFT4.SUSY.SL21Finite
