import AdS5CFT4.Perturbative.QSCAsymptoticCorrection

/-! Vector analytic residual division, using the actual
complex dslope for every original physical row. A zero
even leading value gives two genuine analytic orders. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
open AdS5CFT4.Perturbative.QSC.Transfer
set_option backward.isDefEq.respectTransparency false

def EvenAnalytic(B:ℂ→Vec4):Prop:=Function.Even B ∧ ∀a,AnalyticAt ℂ (fun w=>B w a) 0

theorem constant_even_analytic(v:Vec4):EvenAnalytic (fun _=>v):=⟨fun _=>rfl,fun _=>analyticAt_const⟩

theorem vector_odd_factor(F:ℂ→Vec4)
    (A:∀a,AnalyticAt ℂ (fun w=>F w a) 0)(O:∀a,Function.Odd (fun w=>F w a)):
    ∃G:ℂ→Vec4,EvenAnalytic G ∧ (∀w a,F w a=w*G w a) ∧
      ∀a,G 0 a=deriv (fun w=>F w a) 0:=by
  classical
  choose g ga ge gR gD using fun a=>analytic_odd_divide (fun w=>F w a) (A a) (O a)
  refine ⟨fun w a=>g a w,⟨?_,ga⟩,?_,gD⟩
  · intro w
    funext a
    exact ge a w
  · intro w a
    exact gR a w

theorem vector_even_factor_two(F:ℂ→Vec4)(A:EvenAnalytic F)(Z:F 0=0):
    ∃G:ℂ→Vec4,EvenAnalytic G ∧ ∀w a,F w a=w^2*G w a:=by
  classical
  choose g ga ge gR using fun a=>analytic_even_divide_two (fun w=>F w a)
    (A.2 a) (fun w=>congrFun (A.1 w) a) (congrFun Z a)
  refine ⟨fun w a=>g a w,⟨?_,ga⟩,?_⟩
  · intro w
    funext a
    exact ge a w
  · intro w a
    exact gR a w

theorem vector_even_add(F G:ℂ→Vec4)(A:EvenAnalytic F)(B:EvenAnalytic G):
    EvenAnalytic (fun w=>F w+G w):=by
  refine ⟨?_,?_⟩
  · intro w
    change F (-w)+G (-w)=F w+G w
    rw [A.1 w,B.1 w]
  · intro a
    exact (A.2 a).add (B.2 a)

theorem vector_even_monomial(B:ℂ→Vec4)(A:EvenAnalytic B)(v:Vec4)(n:ℕ):
    EvenAnalytic (fun w a=>B w a+w^(2*n)*v a):=by
  refine ⟨?_,?_⟩
  · intro w
    funext a
    dsimp only
    rw [congrFun (A.1 w) a,pow_mul,pow_mul,neg_sq]
  · intro a
    have H:AnalyticAt ℂ (fun w:ℂ=>w^(2*n)*v a) 0:=by fun_prop
    exact (A.2 a).add H

theorem correction_factor(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(n:ℕ)
    (P:EvenAnalytic p)(R:EvenAnalytic r):
    ∃G:ℂ→Vec4,EvenAnalytic G ∧ (∀w a,correctionResidual p r m h v n w a=w*G w a) ∧
      ∀a,G 0 a= -I*((coeffOperator m (p 0) (r 0) (h-(n:ℂ))*ᵥv) a):=by
  obtain ⟨G,A,J,K⟩:=vector_odd_factor _ (correction_analytic p r m h v n P.2 R.2)
    (correction_odd p r m h v n P.1 R.1)
  refine ⟨G,A,J,?_⟩
  intro a
  exact (K a).trans (correction_jet p r m h v n P.2 R.2 a).deriv

theorem actual_constant_residual(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4):
    actualResidual p r m h (fun _=>v)=correctionResidual p r m h v 0:=by
  funext w a
  unfold actualResidual correctionResidual symResidual shiftedField shiftCorrection
  simp

#print axioms vector_odd_factor
#print axioms vector_even_factor_two
#print axioms correction_factor
end AdS5CFT4.Perturbative.QSC.MixedQ
