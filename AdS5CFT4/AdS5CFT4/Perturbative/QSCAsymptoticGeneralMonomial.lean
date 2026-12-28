import AdS5CFT4.Perturbative.QSCAsymptoticEvenRecursion

/-! The original physical residual acts linearly on a
general even analytic coefficient field. Pulling out
w^n shifts the *actual* charge exponent by n. This
local identity is crucial for uniqueness of normalized
asymptotic jets, rather than uniqueness of an arbitrary
formal recursion scheme. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter BigOperators
open scoped Topology

theorem shifted_general_monomial(s:Vec4)(B:ℂ  →  Vec4)(n:ℕ)(c w:ℂ)(N:1+c*w≠0)(a:Fin 4):
    shiftedField s (fun z b => z^n*B z b) c w a=
      w^n*shiftedField (fun b => s b-(n:ℂ)) B c w a:=by
  unfold shiftedField
  dsimp only
  rw [wShift,div_pow,cpow_sub _ _ N,cpow_natCast]
  ring

theorem actualResidual_linear_sub(p r:ℂ  →  Vec4)(m:Vec4)(h:ℂ)(B C:ℂ  →  Vec4)(w:ℂ)(a:Fin 4):
    actualResidual p r m h (fun z b => B z b-C z b) w a=
      actualResidual p r m h B w a-actualResidual p r m h C w a:=by
  unfold actualResidual symResidual shiftedField
  simp only [Fin.sum_univ_four]
  ring

theorem actualResidual_linear_add(p r:ℂ  →  Vec4)(m:Vec4)(h:ℂ)(B C:ℂ  →  Vec4)(w:ℂ)(a:Fin 4):
    actualResidual p r m h (fun z b => B z b+C z b) w a=
      actualResidual p r m h B w a+actualResidual p r m h C w a:=by
  unfold actualResidual symResidual shiftedField
  simp only [Fin.sum_univ_four]
  ring

theorem actualResidual_general_monomial(p r:ℂ  →  Vec4)(m:Vec4)(h:ℂ)(B:ℂ  →  Vec4)
    (n:ℕ)(w:ℂ)(N:1+(-I/2)*w≠0)(P:1+(I/2)*w≠0)(a:Fin 4):
    actualResidual p r m h (fun z b => z^n*B z b) w a=
      w^n*actualResidual p r m (h-(n:ℂ)) B w a:=by
  unfold actualResidual symResidual
  simp_rw [shifted_general_monomial (fun b => h-m b) B n (-I/2) w N,
    shifted_general_monomial (fun b => h-m b) B n (I/2) w P]
  have E:(fun b:Fin 4 => h-m b-(n:ℂ))=(fun b => h-(n:ℂ)-m b):=by funext b;ring
  rw [E]
  simp only [Fin.sum_univ_four]
  ring

theorem actualResidual_analytic(p r:ℂ  →  Vec4)(m:Vec4)(h:ℂ)(B:ℂ  →  Vec4)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(A:EvenAnalytic B)(a:Fin 4):
    AnalyticAt ℂ (fun w => actualResidual p r m h B w a) 0:=
  symResidual_analytic _ _ _ _ P.2 R.2 (shiftedField_analytic _ _ _ A.2) (shiftedField_analytic _ _ _ A.2) a

theorem local_half_denominators:∀ᶠ w:ℂ in 𝓝 0,1+(-I/2)*w≠0 ∧ 1+(I/2)*w≠0:=by
  have A:ContinuousAt (fun w:ℂ => 1+(-I/2)*w) 0:=by fun_prop
  have B:ContinuousAt (fun w:ℂ => 1+(I/2)*w) 0:=by fun_prop
  exact (A.eventually_ne (by simp)).and (B.eventually_ne (by simp))

#print axioms actualResidual_general_monomial
#print axioms actualResidual_linear_sub
end AdS5CFT4.Perturbative.QSC.MixedQ
