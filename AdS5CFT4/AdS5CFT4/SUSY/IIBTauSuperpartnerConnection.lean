import AdS5CFT4.SUSY.IIBTauSuperpartnerClifford
/-! Genuine AdS Poincare spin connection ensures covariance
of slash P, with the correctly lowered time index. This
derives the covariant Hessian product rule from the actual
coordinate connection rather than choosing a spinor jet
independently of the scalar field. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
set_option backward.isDefEq.respectTransparency false
lemma eta_lower_back(b:Fin 5):ga b=(η b:ℝ) • gLower b:=by
 rw [gLower,smul_smul,eta_square,one_smul]
lemma omega_dual(z:ℝ)(i a b:Fin 5):
 (η b)*(omMixed z i a b)*(η a)= -omMixed z i b a:=by
 have E:=antisymmetric z i a b
 unfold omMixed
 calc
  _=η b*(η a*η a)*om z i a b:=by ring
  _= -η b*om z i b a:=by rw [eta_square,mul_one];linear_combination η b*E
  _=_:=by ring
lemma conn_upper(z:ℝ)(i b:Fin 5):
 conn z i*ga b-ga b*conn z i=
 -∑a:Fin 5,(omMixed z i b a:ℂ) • ga a:=by
 rw [eta_lower_back b,RCLike.real_smul_eq_coe_smul (K:=ℂ),mul_smul_comm,smul_mul_assoc,←smul_sub,conn_on_gamma]
 unfold omegaVector
 rw [Finset.smul_sum,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro a _
 rw [gLower,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,smul_smul,←neg_smul]
 have E:((η b:ℂ)*(omMixed z i a b:ℂ)*(η a:ℂ))= -(omMixed z i b a:ℂ):=by exact_mod_cast omega_dual z i a b
 exact congrArg (fun r:ℂ=>r • ga a) E
lemma aK_neg_general(A:M):aK (-A)= -aK A:=by
 rw [←neg_one_smul ℂ A,aK_smul,neg_one_smul]
lemma aK_sub_general(A B:M):aK (A-B)=aK A-aK B:=by
 rw [sub_eq_add_neg,aK_add,aK_neg_general,sub_eq_add_neg]
lemma aK_sum_general{ι:Type*}(s:Finset ι)(A:ι→M):aK (∑i∈s,A i)=∑i∈s,aK (A i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [aK_zero]
 | insert i s hi ih=>simp [Finset.sum_insert,hi,aK_add,ih]
def cCov(z:ℝ)(i:Fin 5)(p:Fin 5→ℂ)(a:Fin 5):ℂ:=
 -∑b:Fin 5,(omMixed z i b a:ℂ)*p b
theorem slash_connection(z:ℝ)(i:Fin 5)(p:Fin 5→ℂ):
 aK (conn z i)*slashA p-slashA p*aK (conn z i)=slashA (cCov z i p):=by
 unfold slashA cCov
 simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,←Finset.sum_sub_distrib,←smul_sub,aK_mul,←aK_sub_general]
 simp_rw [conn_upper,aK_neg_general,aK_sum_general,aK_smul,smul_neg,Finset.smul_sum,smul_smul]
 simp only [←Finset.sum_neg_distrib,←neg_smul,Finset.sum_smul]
 rw [Finset.sum_comm]
 simp only [mul_comm]
lemma slash_add(p q:Fin 5→ℂ):slashA (p+q)=slashA p+slashA q:=by
 unfold slashA;simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
lemma slash_smul(a:ℂ)(p:Fin 5→ℂ):slashA (a • p)=a • slashA p:=by
 unfold slashA
 simp only [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]
def covH(L z:ℝ)(i:Fin 5)(p dp:Fin 5→ℂ):Fin 5→ℂ:=
 ((z/L:ℝ):ℂ) • (dp+cCov z i p)
def spinCJet(L z:ℝ)(i:Fin 5)(v dv:V16):V16:=
 ((z/L:ℝ):ℂ) • (dv+aK (conn z i) *ᵥ v)
def rawImageJet(p dp:Fin 5→ℂ)(v dv:V16):V16:=
 Complex.I • (slashA dp *ᵥ v+slashA p *ᵥ dv)
theorem true_slash_jet(L z:ℝ)(i:Fin 5)(p dp:Fin 5→ℂ)(v dv:V16):
 spinCJet L z i (lambdaImage p v) (rawImageJet p dp v dv)=
 Complex.I • (slashA (covH L z i p dp) *ᵥ v+slashA p *ᵥ spinCJet L z i v dv):=by
 unfold spinCJet lambdaImage rawImageJet covH
 rw [slash_smul,slash_add]
 simp only [Matrix.mulVec_smul,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,smul_smul,smul_add]
 have E:=slash_connection z i p
 have H:=congrArg (fun A:M16=>A *ᵥ v) E
 simp only [Matrix.sub_mulVec] at H
 rw [show (aK (conn z i)*slashA p) *ᵥ v=
    (slashA p*aK (conn z i)) *ᵥ v+slashA (cCov z i p) *ᵥ v by
    simpa [add_comm] using eq_add_of_sub_eq H]
 module
#print axioms omega_dual
#print axioms slash_connection
#print axioms true_slash_jet
end AdS5CFT4.SUSY.IIBSpin
