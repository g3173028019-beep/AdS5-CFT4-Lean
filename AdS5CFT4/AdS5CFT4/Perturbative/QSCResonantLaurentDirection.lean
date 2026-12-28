import AdS5CFT4.Perturbative.QSCResonantSourceVariation
import AdS5CFT4.Perturbative.QSCKonishiLaurentSource

/-! A physical Laurent coefficient perturbation of
degree k has exactly order w^(2k) in inverse rapidity,
with freely selectable leading vector there. This is
a true change of the original root source with fixed
leading amplitudes, not an arbitrary formal P germ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

def resonantLaurentCoeff(g:ℝ)(k:ℕ)(v:Vec4)(a:Fin 4):ℂ:=
  v a/((g:ℂ)^(kinM a)*(g:ℂ)^(2*k))

def resonantLaurentDirection(g:ℝ)(k:ℕ)(v:Vec4)(a:Fin 4)(x:ℂ):ℂ:=
  resonantLaurentCoeff g k v a*x^k

def resonantReducedDirection(g:ℝ)(k:ℕ)(v:Vec4)(w:ℂ):Vec4:=fun a=>
  (infinityScale g w)^(kinM a)*resonantLaurentCoeff g k v a*(infinityScale g w)^(2*k)

theorem resonant_direction_zero(g:ℝ)(G:0<g)(k:ℕ)(v:Vec4):
    resonantReducedDirection g k v 0=v:=by
  have N:(g:ℂ)≠0:=ofReal_ne_zero.mpr G.ne'
  funext a
  unfold resonantReducedDirection resonantLaurentCoeff
  rw [infinity_scale_zero]
  field_simp [cpow_ne_zero_iff.mpr (Or.inl N),pow_ne_zero _ N]

theorem resonant_direction_even(g:ℝ)(G:0<g)(k:ℕ)(v:Vec4):EvenAnalytic (resonantReducedDirection g k v):=by
  refine ⟨?_,?_⟩
  · intro w
    funext a
    unfold resonantReducedDirection
    rw [infinity_scale_even]
  · intro a
    have S:infinityScale g 0∈Complex.slitPlane:=by
      rw [infinity_scale_zero,Complex.mem_slitPlane_iff];simp [G]
    have A:=infinity_scale_analytic g
    exact ((A.cpow analyticAt_const S).mul analyticAt_const).mul (A.pow _)

theorem resonant_actual_source_shift(g:ℝ)(k:ℕ)(v:Vec4)(f:Fin 4→ℂ→ℂ):
    reducedLaurentP g (fun a x=>f a x+resonantLaurentDirection g k v a x)=
      sourceShift (reducedLaurentP g f) (resonantReducedDirection g k v) k:=by
  funext w a
  unfold reducedLaurentP resonantLaurentDirection sourceShift resonantReducedDirection
  dsimp only
  rw [←pow_mul,mul_pow]
  ring

theorem chiAction_sourceShift(p dp:ℂ→Vec4)(k:ℕ):
    (fun w=>chiAction (sourceShift p dp k w))=
      sourceShift (fun w=>chiAction (p w)) (fun w=>chiAction (dp w)) k:=by
  funext w a
  fin_cases a <;> simp [sourceShift,chiAction] <;>ring

theorem sourceShift_zero(p dp:ℂ→Vec4)(k:ℕ)(K:0<k):sourceShift p dp k 0=p 0:=by
  funext a
  unfold sourceShift
  rw [zero_pow (by omega:2*k≠0),zero_mul,add_zero]

theorem resonant_laurent_leading_unchanged(g:ℝ)(k:ℕ)(K:0<k)(v:Vec4)(f:Fin 4→ℂ→ℂ)(a:Fin 4):
    (f a 0+resonantLaurentDirection g k v a 0)=f a 0:=by
  unfold resonantLaurentDirection
  rw [zero_pow K.ne',mul_zero,add_zero]

theorem resonant_laurent_analytic(g:ℝ)(k:ℕ)(v:Vec4)(f:Fin 4→ℂ→ℂ)(R:ℝ)
    (F:∀a z,‖z‖<R→AnalyticAt ℂ (f a) z)(a:Fin 4)(z:ℂ)(Z:‖z‖<R):
    AnalyticAt ℂ (fun x=>f a x+resonantLaurentDirection g k v a x) z:=
  (F a z Z).add (analyticAt_const.mul (analyticAt_id.pow _))

#print axioms resonant_actual_source_shift
#print axioms resonant_direction_zero
end AdS5CFT4.Perturbative.QSC.MixedQ
