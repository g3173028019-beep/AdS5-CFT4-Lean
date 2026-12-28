import AdS5CFT4.SUSY.IIBTauSuperpartnerConjugate
import AdS5CFT4.SUSY.SchurKillingAdSConnection
/-! Real Lorentzian 5d frame Clifford contractions of the
physical dilatino image. A symmetric covariant Hessian
contracts to its scalar wave operator, while the conjugated
Killing derivative contributes the exact (2−d)=-3 factor.
The sphere Clifford square contributes +5 before multiplication
by i; the same ten-dimensional theory retains its F5 shift. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
set_option backward.isDefEq.respectTransparency false
def ag(i:Fin 5):M16:=aK (ga i)
def agL(i:Fin 5):M16:=aK (gLower i)
def sg(i:Fin 5):M16:=sK (τ i)
lemma ag_cliff(i j:Fin 5):ag i*ag j+ag j*ag i=
 if i=j then (2*(η i:ℂ)) • (1:M16) else 0:=by
 unfold ag
 rw [aK_mul,aK_mul,←aK_add,ga_cliff]
 by_cases E:i=j
 · subst j
   have H:(if i=0 then (-2:ℂ) else 2)=2*(η i:ℂ):=by by_cases J:i=0 <;>simp [J,η]
   rw [H,if_pos rfl,if_pos rfl,aK_smul,aK_one]
 · simp [E,aK_zero]
lemma agL_def(i:Fin 5):agL i=(η i:ℂ) • ag i:=by
 unfold agL ag gLower
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),aK_smul]
 rfl
lemma ag_square(i:Fin 5):ag i*ag i=(η i:ℂ) • (1:M16):=by
 have E:=ag_cliff i i
 rw [if_pos rfl] at E
 apply smul_right_injective M16 (by norm_num:(2:ℂ)≠0)
 simpa only [two_smul,smul_smul] using E
lemma ag_inverse(i:Fin 5):ag i*agL i=1:=by
 rw [agL_def,mul_smul_comm,ag_square,smul_smul]
 have E:((η i:ℂ)*(η i:ℂ))=1:=by exact_mod_cast eta_square i
 rw [E,one_smul]
lemma sg_square(i:Fin 5):sg i*sg i=1:=by
 have E:=tau_cliff i i
 rw [if_pos rfl] at E
 have Q:τ i*τ i=(1:M):=by
  apply smul_right_injective M (by norm_num:(2:ℂ)≠0)
  simpa only [two_smul] using E
 rw [sg,sK_mul,Q,sK_one]
lemma ag_sg_comm(i j:Fin 5):ag i*sg j=sg j*ag i:=crossK _ _
lemma sandwich_term(i j:Fin 5):ag i*ag j*agL i=
 (if i=j then (2:ℂ) • ag j else 0)-ag j:=by
 by_cases E:i=j
 · subst j
   rw [if_pos rfl,mul_assoc,ag_inverse,mul_one,two_smul,add_sub_cancel_right]
 · have A:=ag_cliff i j
   rw [if_neg E] at A
   have B:ag i*ag j= -(ag j*ag i):=eq_neg_of_add_eq_zero_left A
   rw [B,neg_mul,mul_assoc,ag_inverse,mul_one,if_neg E,zero_sub]
theorem sandwich5(j:Fin 5):∑i:Fin 5,ag i*ag j*agL i=(-3:ℂ) • ag j:=by
 simp_rw [sandwich_term,Finset.sum_sub_distrib]
 simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
 rw [←Nat.cast_smul_eq_nsmul ℂ]
 norm_num
 module
def traceH(h:Fin 5→Fin 5→ℂ):ℂ:=∑i,(η i:ℂ)*h i i
set_option backward.isDefEq.respectTransparency true in
theorem symmetric_Hessian(h:Fin 5→Fin 5→ℂ)(sym:∀i j,h i j=h j i):
 (∑i:Fin 5,∑j:Fin 5,h i j • (ag i*ag j))=traceH h • (1:M16):=by
 let A: M16:=∑i:Fin 5,∑j:Fin 5,h i j • (ag i*ag j)
 have S:(∑i:Fin 5,∑j:Fin 5,h i j • (ag j*ag i))=A:=by
  rw [Finset.sum_comm];unfold A
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [sym j i]
 have E:(2:ℂ) • A= (∑i:Fin 5,∑j:Fin 5,h i j • (ag i*ag j+ag j*ag i)):=by
  simp only [smul_add,Finset.sum_add_distrib,S]
  change (2:ℂ) • A=A+A
  module
 have E2:(∑i:Fin 5,∑j:Fin 5,h i j • (ag i*ag j+ag j*ag i))=
    (2*traceH h) • (1:M16):=by
  simp only [ag_cliff,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,smul_smul,traceH,Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl;intro i _
  apply congrArg (fun a:ℂ=>a • (1:M16))
  ring
 rw [E2] at E
 change A=_
 apply smul_right_injective M16 (by norm_num:(2:ℂ)≠0)
 simpa only [smul_smul] using E
#print axioms ag_inverse
#print axioms sandwich5
#print axioms symmetric_Hessian
end AdS5CFT4.SUSY.IIBSpin
