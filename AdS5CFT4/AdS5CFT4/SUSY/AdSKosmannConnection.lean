import AdS5CFT4.SUSY.SchurIIBKillingConnection
/-! Kosmann derivative in the already checked torsion-free Lorentzian
Poincare-AdS coframe. X, J are contravariant coordinate values and
coordinate partial derivatives. The antisymmetric covariant gradient
uses the actual spin/vector connection, not an independently fitted
matrix acting on the Killing spinor seeds. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
abbrev XVec:=Fin 5→ℝ
abbrev JMat:=Fin 5→Fin 5→ℝ
def xLower(L z:ℝ)(X:XVec)(b:Fin 5):ℝ:=L/z*η b*X b
def dxLower(L z:ℝ)(X:XVec)(J:JMat)(a b:Fin 5):ℝ:=
 L/z*η b*J a b-L/z^2*de a rid*η b*X b
def covX(L z:ℝ)(X:XVec)(J:JMat)(a b:Fin 5):ℝ:=
 z/L*(dxLower L z X J a b-∑k:Fin 5,omMixed z a k b*xLower L z X k)
theorem actual_cov_read {L z:ℝ}(hL:L≠0)(hz:z≠0)(X:XVec)(J:JMat)(a b:Fin 5):
 covX L z X J a b=η b*J a b-η b*de a rid*X b/z-
  η b*de a b*X rid/z+de b rid*η a*X a/z:=by
 unfold covX dxLower xLower omMixed om
 fin_cases a <;>fin_cases b <;>
   norm_num [η,de,rid,Fin.sum_univ_succ] <;> field_simp <;> ring
def coordSkew(J:JMat)(a b:Fin 5):ℝ:=η b*J a b-η a*J b a
theorem cov_skew {L z:ℝ}(hL:L≠0)(hz:z≠0)(X:XVec)(J:JMat)(a b:Fin 5):
 covX L z X J a b-covX L z X J b a=
 coordSkew J a b+2/z*(de b rid*η a*X a-de a rid*η b*X b):=by
 rw [actual_cov_read hL hz,actual_cov_read hL hz]
 unfold coordSkew
 have H:η b*de a b=η a*de b a:=by
  by_cases E:a=b
  · subst b;rfl
  · simp [de,E,Ne.symm E]
 linear_combination -(X rid/z)*H
def spinSkew(A:Fin 5→Fin 5→ℝ):M:=
 (1/8:ℂ) • ∑a:Fin 5,∑b:Fin 5,(A a b:ℂ) • (ga a*ga b)
def coordSpin(J:JMat):M:=spinSkew (coordSkew J)
def covSpin(L z:ℝ)(X:XVec)(J:JMat):M:=
 spinSkew (fun a b=>covX L z X J a b-covX L z X J b a)
def xConn(z:ℝ)(X:XVec):M:=∑a:Fin 5,(X a:ℂ) • conn z a
lemma correction_sum(X:XVec):
 (∑a:Fin 5,∑b:Fin 5,((de b rid:ℂ)*(η a:ℂ)*(X a:ℂ)-(de a rid:ℂ)*(η b:ℂ)*(X b:ℂ)) • (ga a*ga b))=
 ∑a:Fin 5,(X a:ℂ) • (gLower a*rGamma-rGamma*gLower a):=by
 simp_rw [sub_smul,Finset.sum_sub_distrib]
 have H1:(∑a:Fin 5,∑b:Fin 5,((de b rid:ℂ)*(η a:ℂ)*(X a:ℂ)) • (ga a*ga b))=
   ∑a:Fin 5,(X a:ℂ) • (gLower a*rGamma):=by
  apply Finset.sum_congr rfl;intro a ha
  rw [show (∑b:Fin 5,((de b rid:ℂ)*(η a:ℂ)*(X a:ℂ)) • (ga a*ga b))=
    ∑b:Fin 5,if b=rid then ((η a:ℂ)*(X a:ℂ)) • (ga a*ga b) else 0 by
     apply Finset.sum_congr rfl;intro b hb
     by_cases H:b=rid <;>simp [de,H]]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold gLower rGamma
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_mul_assoc,smul_smul,mul_comm (X a:ℂ)] <;> rfl
 have H2:(∑a:Fin 5,∑b:Fin 5,((de a rid:ℂ)*(η b:ℂ)*(X b:ℂ)) • (ga a*ga b))=
   ∑b:Fin 5,(X b:ℂ) • (rGamma*gLower b):=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro b hb
  rw [show (∑a:Fin 5,((de a rid:ℂ)*(η b:ℂ)*(X b:ℂ)) • (ga a*ga b))=
    ∑a:Fin 5,if a=rid then ((η b:ℂ)*(X b:ℂ)) • (ga a*ga b) else 0 by
     apply Finset.sum_congr rfl;intro a ha
     by_cases H:a=rid <;>simp [de,H]]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold gLower rGamma
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),mul_smul_comm,smul_smul,mul_comm (X b:ℂ)] <;> rfl
 rw [H1,H2,←Finset.sum_sub_distrib]
 simp [smul_sub]
theorem spin_connection_cancel {L z:ℝ}(hL:L≠0)(hz:z≠0)(X:XVec)(J:JMat):
 xConn z X+covSpin L z X J=coordSpin J:=by
 unfold covSpin coordSpin spinSkew xConn
 simp_rw [cov_skew hL hz X J]
 push_cast
 simp_rw [add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum,smul_add]
 rw [correction_sum]
 have XC:(∑a:Fin 5,(X a:ℂ) • conn z a)=
   (1/(4*(z:ℂ))) • ∑a:Fin 5,(X a:ℂ) • (rGamma*gLower a-gLower a*rGamma):=by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl;intro a ha
  rw [conn_formula,smul_comm (X a:ℂ) (1/(4*(z:ℂ)))]
 rw [XC,smul_smul]
 have E: (1/8:ℂ)*(2/(z:ℂ))=1/(4*(z:ℂ)):=by ring
 rw [E]
 have Q:(∑a:Fin 5,(X a:ℂ) • (gLower a*rGamma-rGamma*gLower a))=
    -(∑a:Fin 5,(X a:ℂ) • (rGamma*gLower a-gLower a*rGamma)):=by
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro a ha;rw [←smul_neg,neg_sub]
 rw [Q,smul_neg]
 module
#print axioms actual_cov_read
#print axioms spin_connection_cancel
end AdS5CFT4.SUSY.IIBSpin.Kosmann
