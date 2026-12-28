import AdS5CFT4.SUSY.PPWaveKSEGeneralSlash
import Mathlib.Analysis.Calculus.Deriv.Add
/-! Homogeneous F5 BFHP family with constant real symmetric
Brinkmann mass B_ij. Source metric g=2du dv+x·Bx du²+dx².
No claim about arbitrary nonhomogeneous pp-waves. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Finset
def profile(B:Matrix Trans Trans ℝ)(x:Trans→ℝ):ℝ:=∑i,∑j,B i j*x i*x j
def Bx(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(i:Trans):ℝ:=∑j,B i j*x j
lemma profile_deriv(B:Matrix Trans Trans ℝ)(sym:∀i j,B i j=B j i)(x dx:Trans→ℝ):
 HasDerivAt (fun t=>profile B (fun i=>x i+t*dx i)) (2*∑i,Bx B x i*dx i) 0:=by
 have H(i:Trans):HasDerivAt (fun t:ℝ=>x i+t*dx i) (dx i) 0:=by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (dx i)).const_add (x i)
 have E(i j:Trans):HasDerivAt (fun t:ℝ=>B i j*(x i+t*dx i)*(x j+t*dx j))
  (B i j*(dx i*x j+x i*dx j)) 0:=by
  convert ((H i).const_mul (B i j)).mul (H j) using 1 <;>simp <;>ring
 have F:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>E i j))
 unfold profile Bx
 apply F.congr_deriv
 simp_rw [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
 have Q:(∑i:Trans,∑j:Trans,B i j*(x i*dx j))=∑i:Trans,∑j:Trans,B i j*(dx i*x j):=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  rw [sym j i];ring
 rw [Q,←two_mul]
 congr 1
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj
 ring
def genGrav(B:Matrix Trans Trans ℝ)(x:Trans→ℝ):M32:=∑i,((Bx B x i/2:ℝ):ℂ) • K i
def genDeriv(B:Matrix Trans Trans ℝ)(j:Trans):M32:=∑i,((B i j/2:ℝ):ℂ) • K i
lemma Bx_shift(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(j:Trans)(t:ℝ)(i:Trans):
 Bx B (shiftAxis x j t) i=Bx B x i+B i j*t:=by
 unfold Bx shiftAxis
 simp [mul_add,sum_add_distrib,mul_ite,eq_comm]
lemma genGrav_shift(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(j:Trans)(t:ℝ):
 genGrav B (shiftAxis x j t)=genGrav B x+(t:ℂ) • genDeriv B j:=by
 unfold genGrav genDeriv
 simp_rw [Bx_shift,add_div,Complex.ofReal_add,add_smul,sum_add_distrib,Finset.smul_sum,smul_smul]
 congr 1
 apply Finset.sum_congr rfl;intro i hi
 congr 1
 push_cast;ring
lemma K_A(lam:ℝ)(i j:Trans):K i*A lam j=0:=by unfold A;rw [mul_smul_comm,KΩzero,smul_zero]
lemma A_K(lam:ℝ)(i j:Trans):A lam i*K j=0:=by
 unfold A Ω
 rw [smul_mul_assoc,smul_mul_assoc,show (K i*V i)*K j=K i*(V i*Lplus)*Tr j by unfold K;noncomm_ring,
 V_plus,show K i*(Lplus*V i)*Tr j=(K i*Lplus)*V i*Tr j by noncomm_ring,
 K_plus,zero_mul,zero_mul,smul_zero,smul_zero]
def genTime(lam:ℝ)(B:Matrix Trans Trans ℝ)(x:Trans→ℝ):M32:=U lam+genGrav B x
def genCurv(lam:ℝ)(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(j:Trans):M32:=
 genDeriv B j+A lam j*genTime lam B x-genTime lam B x*A lam j
def row(lam:ℝ)(B:Matrix Trans Trans ℝ)(j:Trans)(i:Trans):ℝ:=B i j/2+if i=j then 2*lam^2 else 0
theorem genCurv_actual(lam:ℝ)(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(j:Trans):
 genCurv lam B x j=Lplus*trSlash (row lam B j):=by
 unfold genCurv genTime genGrav
 simp_rw [mul_add,add_mul,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,A_K,K_A,smul_zero,Finset.sum_const_zero,add_zero]
 rw [show genDeriv B j+A lam j*U lam-U lam*A lam j=genDeriv B j-gravK lam j by rw [←measured_comm];abel]
 have Q:(∑i:Trans,(((if i=j then 2*lam^2 else 0):ℝ):ℂ) • K i)=(2*(lam:ℂ)^2) • K j:=by
  have E(i:Trans):(((if i=j then 2*lam^2 else 0):ℝ):ℂ) • K i=if i=j then (2*(lam:ℂ)^2) • K i else 0:=by
   by_cases h:i=j <;>simp [h]
  simp_rw [E]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
 calc
  _=genDeriv B j+(2*(lam:ℂ)^2) • K j:=by unfold gravK;rw [show (-2:ℂ)*(lam:ℂ)^2= -(2*(lam:ℂ)^2) by ring,neg_smul,sub_neg_eq_add]
  _=genDeriv B j+(∑i:Trans,(((if i=j then 2*lam^2 else 0):ℝ):ℂ) • K i):=by rw [Q]
  _=_:=by
   unfold genDeriv trSlash row K
   simp_rw [mul_sum,mul_smul_comm,Complex.ofReal_add,add_smul,sum_add_distrib]
/-- Source field-equation condition of BFHP Eq.21 for the
constant homogeneous flux, tr(B)=−32λ². It is separate from
the supersymmetry-curvature obstruction. -/
def sourceEOM(lam:ℝ)(B:Matrix Trans Trans ℝ):Prop:=Matrix.trace B= -32*lam^2
def maximalMass(lam:ℝ):Matrix Trans Trans ℝ:=Matrix.diagonal (fun _=> -4*lam^2)
lemma max_EOM(lam:ℝ):sourceEOM lam (maximalMass lam):=by
 unfold sourceEOM maximalMass Matrix.trace
 simp [Fintype.card_sum]
 ring
lemma all_rows_zero_iff(lam:ℝ)(B:Matrix Trans Trans ℝ):(∀j,row lam B j=0)↔B=maximalMass lam:=by
 constructor
 · intro H
   ext i j
   have E:=congrFun (H j) i
   change B i j/2+(if i=j then 2*lam^2 else 0)=0 at E
   change B i j=(if i=j then -4*lam^2 else 0)
   split_ifs at E ⊢ <;>linarith
 · rintro rfl j
   funext i
   change (if i=j then -4*lam^2 else 0)/2+(if i=j then 2*lam^2 else 0)=0
   split_ifs <;>ring
#print axioms profile_deriv
#print axioms genCurv_actual
#print axioms max_EOM
#print axioms all_rows_zero_iff
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
