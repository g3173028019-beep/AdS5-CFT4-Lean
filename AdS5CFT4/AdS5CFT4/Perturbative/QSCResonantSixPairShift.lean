import AdS5CFT4.Perturbative.QSCResonantSymplecticResidual
import AdS5CFT4.Perturbative.QSCResonantSixCharge
import AdS5CFT4.Perturbative.QSCScalarResonantFactor

/-! At Δ=6 the paired physical h0+h1−1=6 equals
twice the resonant order. The pair of actual shifted
finite seeds has a true scalar even exponent-six
shift, forcing the projected pair residual to vanish
at reciprocal rapidity zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

theorem sixPair_shift(B C:ℂ→Vec4)(c w:ℂ):
    columnPair (shiftedField (fun a=>kinH 6 0-kinM a) B c w)
      (shiftedField (fun a=>kinH 6 1-kinM a) C c w)=
      (1+c*w)^6*columnPair (B (wShift c w)) (C (wShift c w)):=by
  unfold columnPair shiftedField chiAction dotProduct
  norm_num [kinH,kinM,Fin.sum_univ_four,Complex.cpow_ofNat]
  ring

private theorem columnPair_analytic (B C0:ℂ→Vec4)
    (A:∀a,AnalyticAt ℂ (fun w=>B w a) 0)(D:∀a,AnalyticAt ℂ (fun w=>C0 w a) 0):
    AnalyticAt ℂ (fun w=>columnPair (B w) (C0 w)) 0:=by
  have H:(fun w=>columnPair (B w) (C0 w))=(fun w=> -B w 3*C0 w 0+B w 2*C0 w 1+(-B w 1)*C0 w 2+B w 0*C0 w 3):=by
    funext w
    simp [columnPair,chiAction,dotProduct,Fin.sum_univ_four]
  rw [H]
  fun_prop

theorem actual_six_pair_compatibility {p:ℂ→Vec4}{v v':Vec4}
    (S:ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH 6 0) v 3)
    (T:ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH 6 1) v' 3):
    columnPair (S.rem 0) v'+columnPair v (T.rem 0)=0:=by
  let F:ℂ→Vec4:=fun w _=>columnPair (S.B w) (T.B w)
  let G:ℂ→Vec4:=fun w _=>(columnPair (S.rem w) (evenShiftSum kinM (kinH 6 1) T.B w)+
        columnPair (evenShiftSum kinM (kinH 6 0) S.B w) (T.rem w))/2
  have E:EvenAnalytic F:=by
    refine ⟨?_,?_⟩
    · intro w;funext a;unfold F;rw [S.analytic.1 w,T.analytic.1 w]
    · intro a
      exact columnPair_analytic S.B T.B S.analytic.2 T.analytic.2
  have H0:=evenShiftSum_analytic kinM (kinH 6 0) S.B S.analytic
  have H1:=evenShiftSum_analytic kinM (kinH 6 1) T.B T.analytic
  have E1:EvenAnalytic G:=by
    refine ⟨?_,?_⟩
    · intro w;funext a;unfold G;rw [S.regular.1 w,T.regular.1 w,H0.1 w,H1.1 w]
    · intro a
      exact ((columnPair_analytic S.rem _ S.regular.2 H1.2).add
        (columnPair_analytic _ T.rem H0.2 T.regular.2)).div_const
  have R:∀w a,actualResidual (fun _=>0) (fun _=>0) 0 (2*(3:ℂ)) F w a=w^(2*3+1)*G w a:=by
    intro w a
    have J:=actualPair_residual S T w
    rw [sixPair_shift,sixPair_shift] at J
    unfold actualResidual symResidual shiftedField F G
    simp only [Pi.zero_apply,sub_zero,mul_zero]
    norm_num [Complex.cpow_ofNat] at J ⊢
    exact J
  have Z:=congrFun (zeroSource_resonant_center F G 3 (by decide) E E1 R) (0:Fin 4)
  unfold G at Z
  rw [evenShiftSum_zero,evenShiftSum_zero,S.atZero,T.atZero,columnPair_add_right,columnPair_add_left] at Z
  simp only [Pi.zero_apply] at Z
  linear_combination Z

#print axioms sixPair_shift
#print axioms actual_six_pair_compatibility
end AdS5CFT4.Perturbative.QSC.MixedQ
