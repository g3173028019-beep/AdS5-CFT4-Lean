import AdS5CFT4.Perturbative.QSCAsymptoticGeneralMonomial

/-! The first physical residual jet for a general even
analytic field is determined solely by its central
value. Actual analytic division of its difference from
the constant field gains two powers, so its first
residual derivative vanishes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped Topology

theorem even_vector_sub_const(B:ℂ  →  Vec4)(A:EvenAnalytic B):
    EvenAnalytic (fun w => B w-B 0):=by
  refine ⟨fun w => by dsimp only;rw [A.1 w],fun a => (A.2 a).sub analyticAt_const⟩

theorem residual_constant_plus(p r:ℂ  →  Vec4)(m:Vec4)(h:ℂ)(B:ℂ  →  Vec4)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(A:EvenAnalytic B)(a:Fin 4):
    HasDerivAt (fun w => actualResidual p r m h B w a)
      (-I*((coeffOperator m (p 0) (r 0) h*ᵥB 0) a)) 0:=by
  let v:=B 0
  have Z:(fun w => B w-B 0) 0=0:=sub_self _
  obtain ⟨G,GA,fac⟩:=vector_even_factor_two _ (even_vector_sub_const B A) Z
  have B0:B=(fun w a => v a+w^2*G w a):=by
    funext w b
    have E:=fac w b
    change B w b-B 0 b=w^2*G w b at E
    change B w b=B 0 b+w^2*G w b
    linear_combination E
  let F:ℂ  →  ℂ:=fun w => actualResidual p r m h (fun _ => v) w a
  let H:ℂ  →  ℂ:=fun w => actualResidual p r m (h-2) G w a
  have FD:HasDerivAt F (-I*((coeffOperator m (p 0) (r 0) h*ᵥv) a)) 0:=by
    unfold F
    rw [actual_constant_residual]
    simpa using correction_jet p r m h v 0 P.2 R.2 a
  have HA:AnalyticAt ℂ H 0:=actualResidual_analytic p r m _ G P R GA a
  have P2:HasDerivAt (fun w:ℂ => w^2) 0 0:=by
    simpa using hasDerivAt_pow 2 (0:ℂ)
  have K:HasDerivAt (fun w:ℂ => w^2*H w) 0 0:=by
    simpa using P2.fun_mul HA.differentiableAt.hasDerivAt
  have J:HasDerivAt (fun w:ℂ => F w+w^2*H w) (-I*((coeffOperator m (p 0) (r 0) h*ᵥv) a)) 0:=by
    simpa only [add_zero] using FD.fun_add K
  have E:(fun w => actualResidual p r m h B w a)=ᶠ[𝓝 0](fun w => F w+w^2*H w):=by
    filter_upwards [local_half_denominators] with w W
    rw [B0,actualResidual_linear_add,actualResidual_general_monomial p r m h G 2 w W.1 W.2]
    rfl
  exact J.congr_of_eventuallyEq E

#print axioms residual_constant_plus
end AdS5CFT4.Perturbative.QSC.MixedQ
