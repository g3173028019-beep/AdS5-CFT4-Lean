import AdS5CFT4.Perturbative.QSCKonishiRealTrial

/-! Instantiate the original real coefficient trial
space in our fixed symplectic leading gauge. In this
gauge the first two Laurent P rows are real and the
last two imaginary (the author's equivalent gauge
has the opposite row reality). -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Polynomial
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def kinRealitySign:Vec4:=![1,1,-1,-1]
def kinRealityPhase:Vec4:=![1,1,I,I]

theorem kinRealitySigns:PhysicalRealitySigns kinRealitySign:=by
  refine ⟨?_,?_,?_⟩
  · intro a
    fin_cases a <;>simp [kinRealitySign]
  · norm_num [kinRealitySign]
  · norm_num [kinRealitySign]

theorem kinRealityPhase_conj(a:Fin 4):
    conj (kinRealityPhase a)=kinRealitySign a*kinRealityPhase a:=by
  fin_cases a <;>simp [kinRealityPhase,kinRealitySign]

theorem kinInputA_conj(d:ℝ)(a:Fin 4):
    conj (kinInputA d a)=kinRealitySign a*kinInputA d a:=by
  have A:kinProducts d 0=I*(((d^2-16)*(d^2-4)/96:ℝ):ℂ):=by
    change I*((d:ℂ)^2-16)*((d:ℂ)^2-4)/96=_
    push_cast
    ring
  have B:kinProducts d 1= -I*(((d^2)*(d^2-4)/32:ℝ):ℂ):=by
    change -I*(d:ℂ)^2*((d:ℂ)^2-4)/32=_
    push_cast
    ring
  fin_cases a
  · simp [kinInputA,kinRealitySign]
  · simp [kinInputA,kinRealitySign]
  · change conj (kinProducts d 1)=(-1:ℂ)*kinProducts d 1
    rw [B,map_mul,map_neg,conj_I,conj_ofReal]
    ring
  · change conj (-kinProducts d 0)=(-1:ℂ)*(-kinProducts d 0)
    rw [A,map_neg,map_mul,conj_I,conj_ofReal]
    ring

def realTrialCoefficients(c:Fin 4→Polynomial ℝ):Fin 4→Polynomial ℂ:=
  fun a=>Polynomial.C (kinRealityPhase a)*(c a).map Complex.ofRealHom

theorem real_poly_eval_conj(p:Polynomial ℝ)(w:ℂ):
    conj ((p.map Complex.ofRealHom).eval (conj w))=(p.map Complex.ofRealHom).eval w:=by
  have H:((starRingEnd ℂ).comp Complex.ofRealHom)=Complex.ofRealHom:=by
    ext x
    simp
  rw [←Polynomial.eval_map_apply (p:=p.map Complex.ofRealHom) (starRingEnd ℂ) (conj w),Polynomial.map_map,H,conj_conj]

theorem real_coeff_eval_conj(c:Fin 4→Polynomial ℝ)(a:Fin 4)(w:ℂ):
    conj ((realTrialCoefficients c a).eval (conj w))=kinRealitySign a*(realTrialCoefficients c a).eval w:=by
  unfold realTrialCoefficients
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,map_mul,kinRealityPhase_conj,real_poly_eval_conj]
  ring

theorem real_trial_laurent(g d:ℝ)(c:Fin 4→Polynomial ℝ):
    LaurentReality kinRealitySign (trialLaurent g d (realTrialCoefficients c)):=by
  intro a w
  unfold trialLaurent
  simp only [map_add,map_mul,map_zpow₀,conj_ofReal,kinInputA_conj,conj_conj,real_coeff_eval_conj]
  ring

theorem real_parameter_trial_exists(g d:ℝ)(G:0<g)(D:4<d)(E:d<5)(c:Fin 4→Polynomial ℝ):
    ∃T:PhysicalTrial g d (realTrialCoefficients c),∀z,0<z.im→
      T.mixed.Q (upperFlip z)=matrixReflection kinRealitySign d (T.mixed.Q z):=
  reflecting_polynomial_trial_exists g d G D E _ kinRealitySign kinRealitySigns (real_trial_laurent g d c)

#print axioms kinInputA_conj
#print axioms real_trial_laurent
#print axioms real_parameter_trial_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
