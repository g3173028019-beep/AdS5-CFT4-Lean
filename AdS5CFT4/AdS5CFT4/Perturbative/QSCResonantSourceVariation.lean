import AdS5CFT4.Perturbative.QSCResonantStepActual

/-! Original symmetric QQ residual under a genuine
analytic source change at the resonant even order.
The existing lower-order seed stays valid exactly;
its first obstruction changes by the genuine
rank-one forcing, with no dropped nonlinear source
terms in the finite residual. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

def sourceShift(p dp:ℂ→Vec4)(k:ℕ)(w:ℂ):Vec4:=fun a=>p w a+w^(2*k)*dp w a

theorem sourceShift_even(p dp:ℂ→Vec4)(k:ℕ)(P:EvenAnalytic p)(D:EvenAnalytic dp):
    EvenAnalytic (sourceShift p dp k):=by
  refine ⟨?_,?_⟩
  · intro w
    funext a
    unfold sourceShift
    rw [P.1 w,D.1 w]
    simp only [pow_mul,neg_sq]
  · intro a
    unfold sourceShift
    exact (P.2 a).add ((analyticAt_id.pow _).mul (D.2 a))

def evenShiftSum(m:Vec4)(h:ℂ)(B:ℂ→Vec4)(w:ℂ):Vec4:=
  shiftedField (fun a=>h-m a) B (-I/2) w+shiftedField (fun a=>h-m a) B (I/2) w

theorem evenShiftSum_analytic(m:Vec4)(h:ℂ)(B:ℂ→Vec4)(A:EvenAnalytic B):
    EvenAnalytic (evenShiftSum m h B):=by
  refine ⟨?_,?_⟩
  · intro w
    unfold evenShiftSum
    rw [shiftedField_reflect _ _ A.1,shiftedField_reflect _ _ A.1,neg_div,neg_neg,add_comm]
  · intro a
    exact (shiftedField_analytic _ _ _ A.2 a).add (shiftedField_analytic _ _ _ A.2 a)

theorem evenShiftSum_zero(m:Vec4)(h:ℂ)(B:ℂ→Vec4):
    evenShiftSum m h B 0=B 0+B 0:=by
  funext a
  unfold evenShiftSum shiftedField wShift
  simp

def sourceResidualVariation(p r dp dr:ℂ→Vec4)(m:Vec4)(h:ℂ)(B:ℂ→Vec4)(k:ℕ)(w:ℂ):Vec4:=
  let F:=evenShiftSum m h B w
  fun a=> (dp w a*(r w⬝ᵥF)+p w a*(dr w⬝ᵥF)+w^(2*k)*dp w a*(dr w⬝ᵥF))/2

theorem sourceResidualVariation_even(p r dp dr B:ℂ→Vec4)(m:Vec4)(h:ℂ)(k:ℕ)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(DP:EvenAnalytic dp)(DR:EvenAnalytic dr)(A:EvenAnalytic B):
    EvenAnalytic (sourceResidualVariation p r dp dr m h B k):=by
  have F:=evenShiftSum_analytic m h B A
  refine ⟨?_,?_⟩
  · intro w
    funext a
    unfold sourceResidualVariation
    rw [P.1 w,R.1 w,DP.1 w,DR.1 w,F.1 w]
    simp only [pow_mul,neg_sq]
  · intro a
    unfold sourceResidualVariation dotProduct
    have X:=P.2 a
    have Y:=DP.2 a
    have V(b:Fin 4):AnalyticAt ℂ (fun w=>r w b) 0:=R.2 b
    have W(b:Fin 4):AnalyticAt ℂ (fun w=>dr w b) 0:=DR.2 b
    have Z(b:Fin 4):AnalyticAt ℂ (fun w=>evenShiftSum m h B w b) 0:=F.2 b
    simp only [Fin.sum_univ_four]
    fun_prop

theorem actualResidual_source_variation(p r dp dr B:ℂ→Vec4)(m:Vec4)(h:ℂ)(k:ℕ)(w:ℂ)(a:Fin 4):
    actualResidual (sourceShift p dp k) (sourceShift r dr k) m h B w a=
      actualResidual p r m h B w a-w^(2*k+1)*sourceResidualVariation p r dp dr m h B k w a:=by
  unfold actualResidual symResidual sourceShift sourceResidualVariation evenShiftSum dotProduct
  simp only [Pi.add_apply,Fin.sum_univ_four,pow_succ]
  ring

def ColumnSeed.sourcePerturb {p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S:ColumnSeed p r m h v k)(dp dr:ℂ→Vec4)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (DP:EvenAnalytic dp)(DR:EvenAnalytic dr):
    ColumnSeed (sourceShift p dp k) (sourceShift r dr k) m h v k where
  B:=S.B
  analytic:=S.analytic
  atZero:=S.atZero
  rem:=fun w=>S.rem w-sourceResidualVariation p r dp dr m h S.B k w
  regular:=even_vector_sub _ _ S.regular (sourceResidualVariation_even _ _ _ _ _ _ _ _ P R DP DR S.analytic)
  factor:=by
    intro w a
    rw [actualResidual_source_variation,S.factor,Pi.sub_apply,mul_sub]

theorem ColumnSeed.sourcePerturb_center {p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S:ColumnSeed p r m h v k)(K:0<k)(dp dr:ℂ→Vec4)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (DP:EvenAnalytic dp)(DR:EvenAnalytic dr)(a:Fin 4):
    (S.sourcePerturb dp dr P R DP DR).rem 0 a=
      S.rem 0 a-dp 0 a*(r 0⬝ᵥv)-p 0 a*(dr 0⬝ᵥv):=by
  unfold ColumnSeed.sourcePerturb
  change S.rem 0 a-sourceResidualVariation p r dp dr m h S.B k 0 a=_
  unfold sourceResidualVariation
  rw [evenShiftSum_zero,S.atZero,zero_pow (by omega:2*k≠0)]
  simp only [zero_mul,add_zero,dotProduct,Pi.add_apply,Fin.sum_univ_four]
  ring

#print axioms actualResidual_source_variation
#print axioms ColumnSeed.sourcePerturb_center
end AdS5CFT4.Perturbative.QSC.MixedQ
