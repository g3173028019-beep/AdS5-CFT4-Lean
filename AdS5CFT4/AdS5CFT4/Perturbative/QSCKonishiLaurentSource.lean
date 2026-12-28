import AdS5CFT4.Perturbative.QSCZhukovskyInfinityChart
import AdS5CFT4.Perturbative.QSCKonishiLeftRightSource
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! Literal finite-coupling symmetric-state P_a(u) =
x(u)^(-m_a) f_a(x(u)^(-2)) on the physical short-cut
sheet. The normalized even analytic source near
infinity is derived from this actual Laurent chart,
including exact left-right null and leading products. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter Matrix
open AdS5CFT4.Perturbative.QSC.ShortCut (exterior exterior_spec exterior_ne exterior_derivative)
set_option backward.isDefEq.respectTransparency false

def laurentP(g:ℝ)(f:Fin 4→ℂ→ℂ)(u:ℂ):Vec4:=fun a=>
  (exterior g u)⁻¹^(kinMInt a)*f a (((exterior g u)⁻¹)^2)

def reducedLaurentP(g:ℝ)(f:Fin 4→ℂ→ℂ)(w:ℂ):Vec4:=fun a=>
  (infinityScale g w)^(kinM a)*f a ((w*infinityScale g w)^2)

def LaurentAnalytic(f:Fin 4→ℂ→ℂ):Prop:=∀a z,‖z‖<1→AnalyticAt ℂ (f a) z

theorem reducedLaurentP_even_analytic(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f):
    EvenAnalytic (reducedLaurentP g f):=by
  have A:=infinity_scale_analytic g
  refine ⟨?_,?_⟩
  · intro w
    funext a
    unfold reducedLaurentP
    rw [infinity_scale_even g w,neg_mul,neg_sq]
  · intro a
    have B:AnalyticAt ℂ (fun w:ℂ=>(w*infinityScale g w)^2) 0:=(analyticAt_id.mul A).pow _
    have C:AnalyticAt ℂ (f a) ((0*infinityScale g 0)^2):=F a _ (by simp)
    have S:infinityScale g 0∈Complex.slitPlane:=by
      rw [infinity_scale_zero,Complex.mem_slitPlane_iff];simp [G]
    exact (A.cpow analyticAt_const S).mul (AnalyticAt.comp (g:=f a) (f:=fun w:ℂ=>(w*infinityScale g w)^2) C B)

theorem laurentP_upper_diff(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f):
    UpperDiff (laurentP g f):=by
  intro u U a
  have O:=upper_slit g u U
  have H:=(exterior_derivative g G O).differentiableAt
  have E:=exterior_ne g u G O
  have I0:DifferentiableAt ℂ (fun z=>(exterior g z)⁻¹) u:=H.inv E
  have J:DifferentiableAt ℂ (fun z=>(exterior g z)⁻¹^(kinMInt a)) u:=
    I0.zpow (Or.inl (inv_ne_zero E))
  have K:‖((exterior g u)⁻¹)^2‖<1:=by
    rw [norm_pow,norm_inv]
    have N:‖exterior g u‖⁻¹<1:=(inv_lt_one₀ (by linarith [(exterior_spec g u G O).1])).mpr (exterior_spec g u G O).1
    nlinarith [inv_nonneg.mpr (norm_nonneg (exterior g u))]
  have T: DifferentiableAt ℂ (fun z=>f a (((exterior g z)⁻¹)^2)) u:=
    (F a _ K).differentiableAt.comp u (I0.pow _)
  exact J.mul T

theorem laurentP_chart_exact(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(z:ℂ)(Z:0<z.im)
    (N:1+infinityRad g z⁻¹≠0)(S:infinityScale g z⁻¹≠0)(T:‖z⁻¹*infinityScale g z⁻¹‖<1):
    laurentP g f z=physicalPChart (reducedLaurentP g f) z:=by
  funext a
  unfold laurentP physicalPChart reducedLaurentP
  rw [reciprocal_exterior_chart g G z Z N S T,kinM_as_int,←Int.cast_neg,cpow_intCast,cpow_intCast,mul_zpow,_root_.inv_zpow,_root_.zpow_neg,mul_assoc]

theorem laurentP_eventual_chart(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ):
    ∃H:ℝ,∀z,Above H z→laurentP g f z=physicalPChart (reducedLaurentP g f) z:=by
  obtain ⟨ρ,ρ0,J⟩:=infinity_chart_radius g G
  refine ⟨max 1 ρ⁻¹,?_⟩
  intro z Z
  have Q:High ρ z:=⟨(le_max_left _ _).trans_lt Z,(le_max_right _ _).trans_lt Z⟩
  obtain ⟨N,S,T⟩:=J z⁻¹ (high_reciprocal ρ ρ0 z Q)
  exact laurentP_chart_exact g G f z (by linarith [Q.1]) N S T

theorem reducedLaurentP_leading(g:ℝ)(f:Fin 4→ℂ→ℂ)(a:Fin 4):
    reducedLaurentP g f 0 a=(g:ℂ)^(kinMInt a)*f a 0:=by
  unfold reducedLaurentP
  rw [infinity_scale_zero,kinM_as_int,cpow_intCast]
  simp

theorem actual_laurent_data(g d:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)
    (A:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA d a):
    ∃X:KonishiUpperData d,X.P=laurentP g f ∧ X.R=(fun w=>chiAction (laurentP g f w)):=by
  let p:=reducedLaurentP g f
  let P:=laurentP g f
  have B:EvenAnalytic p:=reducedLaurentP_even_analytic g G f F
  have C:UpperDiff P:=laurentP_upper_diff g G f F
  have E:p 0=kinInputA d:=by funext a;exact (reducedLaurentP_leading g f a).trans (A a)
  obtain ⟨H,J⟩:=laurentP_eventual_chart g G f
  refine ⟨⟨p,fun w=>chiAction (p w),B,chiAction_even_analytic _ B,fun _=>chiAction_null _,?_,
    P,fun w=>chiAction (P w),C,chiAction_upper_diff _ C,fun _ _=>chiAction_null _,H,J,?_⟩,rfl,rfl⟩
  · intro a
    rw [E]
    exact kinInputA_products d a
  · intro z Z
    change chiAction (laurentP g f z)=physicalRChart (fun w=>chiAction (p w)) z
    rw [J z Z]
    exact chiAction_physical_chart p z

theorem laurent_physical_mixed(g d:ℝ)(G:0<g)(D:4<d)(E:d<5)(f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)
    (A:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA d a):
    ∃X:KonishiUpperData d,X.P=laurentP g f ∧ X.R=(fun w=>chiAction (laurentP g f w)) ∧
      Nonempty (KonishiMixedSolution X):=by
  obtain ⟨X,P,R⟩:=actual_laurent_data g d G f F A
  exact ⟨X,P,R,konishi_mixed_exists d D E X⟩

#print axioms actual_laurent_data
#print axioms laurent_physical_mixed
end AdS5CFT4.Perturbative.QSC.MixedQ
