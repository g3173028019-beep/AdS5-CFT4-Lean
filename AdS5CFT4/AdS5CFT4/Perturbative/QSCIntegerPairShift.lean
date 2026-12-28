import AdS5CFT4.Perturbative.QSCIntegerPairProjection
import AdS5CFT4.Perturbative.QSCScalarResonantFactor

/-! The genuine shifted bilinear of columns 0,1
has exponent Δ. At any even integer dimension
Δ=2k>4, the scalar resonance center vanishes,
giving the single paired compatibility condition
for the two actual simultaneous resonant columns. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

private theorem cpow_mul_resonant(z e f:ℂ)(E:e≠0)(F:f≠0)(S:e+f≠0):z^e*z^f=z^(e+f):=by
  by_cases Z:z=0
  · subst z;simp [zero_cpow E,zero_cpow F,zero_cpow S]
  · exact (cpow_add _ _ Z).symm

theorem pairShift_physical_all(d:ℝ)(D:4<d)(B C0:ℂ→Vec4)(c w:ℂ):
    columnPair (shiftedField (fun a=>kinH d 0-kinM a) B c w)
      (shiftedField (fun a=>kinH d 1-kinM a) C0 c w)=
      (1+c*w)^(d:ℂ)*columnPair (B (wShift c w)) (C0 (wShift c w)):=by
  let z:ℂ:=1+c*w
  let u:=wShift c w
  let h(a:Fin 4):ℂ:=kinH d 0-kinM a
  let l(a:Fin 4):ℂ:=kinH d 1-kinM a
  have H(a b:Fin 4)(J:kinM a+kinM b=1):z^(h a)*z^(l b)=z^(d:ℂ):=by
    have E:h a+l b=(d:ℂ):=by
      unfold h l
      have H0:kinH d 0+kinH d 1=(d:ℂ)+1:=by simp [kinH];ring
      linear_combination H0-J
    rw [cpow_mul_resonant z _ _ (sub_ne_zero.mpr (kinH_m_regular_all d D 0 a))
      (sub_ne_zero.mpr (kinH_m_regular_all d D 1 b)) (by rw [E];exact ofReal_ne_zero.mpr (by linarith)),E]
  have E0:=H 3 0 (by norm_num [kinM])
  have E1:=H 2 1 (by norm_num [kinM])
  have E2:=H 1 2 (by norm_num [kinM])
  have E3:=H 0 3 (by norm_num [kinM])
  unfold columnPair shiftedField chiAction dotProduct
  simp only [Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  change -(z^(h 3)*B u 3)*(z^(l 0)*C0 u 0)+(z^(h 2)*B u 2)*(z^(l 1)*C0 u 1)+
      -(z^(h 1)*B u 1)*(z^(l 2)*C0 u 2)+(z^(h 0)*B u 0)*(z^(l 3)*C0 u 3)=_
  calc
    _= -(z^(h 3)*z^(l 0))*B u 3*C0 u 0+(z^(h 2)*z^(l 1))*B u 2*C0 u 1+
        -(z^(h 1)*z^(l 2))*B u 1*C0 u 2+(z^(h 0)*z^(l 3))*B u 0*C0 u 3:=by ring
    _=_:=by
      rw [E0,E1,E2,E3]
      change _=z^(d:ℂ)*(-B u 3*C0 u 0+B u 2*C0 u 1+(-B u 1)*C0 u 2+B u 0*C0 u 3)
      ring

private theorem pair_analytic_general (B C0:ℂ→Vec4)
    (A:∀a,AnalyticAt ℂ (fun w=>B w a) 0)(D:∀a,AnalyticAt ℂ (fun w=>C0 w a) 0):
    AnalyticAt ℂ (fun w=>columnPair (B w) (C0 w)) 0:=by
  have H:(fun w=>columnPair (B w) (C0 w))=(fun w=> -B w 3*C0 w 0+B w 2*C0 w 1+(-B w 1)*C0 w 2+B w 0*C0 w 3):=by
    funext w
    simp [columnPair,chiAction,dotProduct,Fin.sum_univ_four]
  rw [H]
  fun_prop

theorem actual_even_pair_compatibility {p:ℂ→Vec4}{v v':Vec4}(k:ℕ)(K:2<k)
    (S:ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH (2*(k:ℝ)) 0) v k)
    (T:ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH (2*(k:ℝ)) 1) v' k):
    columnPair (S.rem 0) v'+columnPair v (T.rem 0)=0:=by
  let d:=2*(k:ℝ)
  have D:4<d:=by
    have A:(2:ℝ)<(k:ℝ):=by exact_mod_cast K
    unfold d
    linarith
  let F:ℂ→Vec4:=fun w _=>columnPair (S.B w) (T.B w)
  let G:ℂ→Vec4:=fun w _=>(columnPair (S.rem w) (evenShiftSum kinM (kinH d 1) T.B w)+
        columnPair (evenShiftSum kinM (kinH d 0) S.B w) (T.rem w))/2
  have E:EvenAnalytic F:=by
    refine ⟨?_,?_⟩
    · intro w;funext a;unfold F;rw [S.analytic.1 w,T.analytic.1 w]
    · intro a
      exact pair_analytic_general S.B T.B S.analytic.2 T.analytic.2
  have H0:=evenShiftSum_analytic kinM (kinH d 0) S.B S.analytic
  have H1:=evenShiftSum_analytic kinM (kinH d 1) T.B T.analytic
  have E1:EvenAnalytic G:=by
    refine ⟨?_,?_⟩
    · intro w;funext a;unfold G;rw [S.regular.1 w,T.regular.1 w,H0.1 w,H1.1 w]
    · intro a
      exact ((pair_analytic_general S.rem _ S.regular.2 H1.2).add
        (pair_analytic_general _ T.rem H0.2 T.regular.2)).div_const
  have R:∀w a,actualResidual (fun _=>0) (fun _=>0) 0 (2*(k:ℂ)) F w a=w^(2*k+1)*G w a:=by
    intro w a
    have J:=actualPair_residual S T w
    change columnPair (shiftedField (fun a=>kinH d 0-kinM a) S.B (-I/2) w)
      (shiftedField (fun a=>kinH d 1-kinM a) T.B (-I/2) w)-
      columnPair (shiftedField (fun a=>kinH d 0-kinM a) S.B (I/2) w)
      (shiftedField (fun a=>kinH d 1-kinM a) T.B (I/2) w)=w^(2*k+1)*G w a at J
    rw [pairShift_physical_all d D,pairShift_physical_all d D] at J
    unfold actualResidual symResidual shiftedField F
    simp only [Pi.zero_apply,sub_zero,mul_zero]
    simpa [d] using J
  have Z:=congrFun (zeroSource_resonant_center F G k (by omega) E E1 R) (0:Fin 4)
  unfold G at Z
  rw [evenShiftSum_zero,evenShiftSum_zero,S.atZero,T.atZero,columnPair_add_right,columnPair_add_left] at Z
  simp only [Pi.zero_apply] at Z
  linear_combination Z

#print axioms pairShift_physical_all
#print axioms actual_even_pair_compatibility
end AdS5CFT4.Perturbative.QSC.MixedQ
