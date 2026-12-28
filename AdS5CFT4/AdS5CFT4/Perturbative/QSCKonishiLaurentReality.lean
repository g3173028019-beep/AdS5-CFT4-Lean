import AdS5CFT4.Perturbative.QSCKonishiSeedReflection
import AdS5CFT4.Perturbative.QSCKonishiCutRootContinuous

/-! Actual Laurent P data with physical real/imaginary
coefficients give both real inverse-rapidity germs and
the true reflected exterior-sheet P. This uses actual
Zhukovsky root uniqueness, not a continuation of the
square root across an unrelated sheet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.ShortCut (exterior exterior_spec exterior_unique slit cut)
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

def LaurentReality(s:Vec4)(f:Fin 4→ℂ→ℂ):Prop:=
  ∀a w,conj (f a (conj w))=s a*f a w

def PhysicalRealitySigns(s:Vec4):Prop:=RowSigns s ∧ s 3= -s 0 ∧ s 2= -s 1

theorem laurent_reality_reverse(s:Vec4)(f:Fin 4→ℂ→ℂ)(S:RowSigns s)(R:LaurentReality s f)(a:Fin 4)(w:ℂ):
    f a (conj w)=s a*conj (f a w):=by
  have H:=congrArg conj (R a w)
  simpa only [conj_conj,map_mul,(S a).1] using H

theorem rapidity_flip(g:ℝ)(z:ℂ):rapidity g (upperFlip z)=upperFlip (rapidity g z):=by
  unfold rapidity upperFlip
  simp [map_add,map_mul]
  ring

theorem exterior_flip(g:ℝ)(G:0<g)(z:ℂ)(Z:0<z.im):
    exterior g (upperFlip z)=upperFlip (exterior g z):=by
  have M:z∈slit g:=by intro H;exact Z.ne' H.1
  have N:upperFlip z∈slit g:=by intro H;exact Z.ne' (by simpa using H.1)
  obtain ⟨A,B⟩:=exterior_spec g z G M
  obtain ⟨C,D⟩:=exterior_spec g (upperFlip z) G N
  apply exterior_unique g G C (by simpa using A)
  rw [D,rapidity_flip,B]

theorem parity_zpow(w:ℂ)(a:Fin 4):(-w)^(kinMInt a)=mParity a*w^(kinMInt a):=by
  fin_cases a <;>simp [kinMInt,mParity,neg_sq,_root_.zpow_neg]

theorem laurent_root_flip(s:Vec4)(f:Fin 4→ℂ→ℂ)(S:RowSigns s)(R:LaurentReality s f)(x:ℂ)(a:Fin 4):
    laurentAtRoot f (upperFlip x) a=rowFlip s a*conj (laurentAtRoot f x a):=by
  unfold laurentAtRoot rowFlip
  rw [←upperFlip_inv]
  unfold upperFlip
  rw [parity_zpow,neg_sq,←map_pow,laurent_reality_reverse s f S R,map_mul,map_zpow₀]
  ring

theorem actual_P_flip(s:Vec4)(f:Fin 4→ℂ→ℂ)(S:RowSigns s)(R:LaurentReality s f)(g:ℝ)(G:0<g)(z:ℂ)(Z:0<z.im)(a:Fin 4):
    laurentP g f (upperFlip z) a=rowFlip s a*conj (laurentP g f z a):=by
  change laurentAtRoot f (exterior g (upperFlip z)) a=rowFlip s a*conj (laurentAtRoot f (exterior g z) a)
  rw [exterior_flip g G z Z,laurent_root_flip s f S R]

theorem chi_conj_reality(s:Vec4)(P:PhysicalRealitySigns s)(v:Vec4):
    chiAction (fun a=>rowFlip s a*conj (v a))=(fun a=>rowFlip s a*conj (chiAction v a)):=by
  funext a
  fin_cases a <;>simp [chiAction,rowFlip,mParity,P.2.1,P.2.2] <;>ring

theorem real_infinity_scale_near_zero(g:ℝ):
    ∀ᶠ(t:ℝ) in 𝓝 0,conj (infinityScale g (t:ℂ))=infinityScale g (t:ℂ):=by
  have C:ContinuousAt (fun t:ℝ=>1-4*g^2*t^2) 0:=by fun_prop
  have J:∀ᶠ (t:ℝ) in 𝓝 0,0<1-4*g^2*t^2:=continuousAt_const.eventually_lt C (by norm_num)
  filter_upwards [J] with t T
  let x:ℂ:=1-4*(g:ℂ)^2*(t:ℂ)^2
  have X:x=((1-4*g^2*t^2:ℝ):ℂ):=by unfold x;push_cast;ring
  have A:x.arg≠Real.pi:=by rw [X,Complex.arg_ofReal_of_nonneg T.le];exact Real.pi_ne_zero.symm
  have B:conj x=x:=by rw [X,conj_ofReal]
  have H:conj (1/2:ℂ)=1/2:=by simp [div_eq_mul_inv,conj_two_actual]
  have F:conj (infinityRad g (t:ℂ))=infinityRad g (t:ℂ):=by
    change conj (x^(1/2:ℂ))=x^(1/2:ℂ)
    have J0:=Complex.conj_cpow x (1/2:ℂ) A
    rw [B,H] at J0
    exact J0.symm
  unfold infinityScale
  simp [div_eq_mul_inv,conj_two_actual,F]

theorem reduced_laurent_reality_germ(s:Vec4)(f:Fin 4→ℂ→ℂ)(R:LaurentReality s f)(g:ℝ):
    RealGerm s (reducedLaurentP g f):=by
  filter_upwards [real_infinity_scale_near_zero g] with t T
  intro a
  unfold reducedLaurentP
  rw [kinM_as_int,cpow_intCast,map_mul,map_zpow₀,T]
  let w:ℂ:=((t:ℂ)*infinityScale g (t:ℂ))^2
  have W:conj w=w:=by unfold w;simp [T]
  have F:=R a w
  rw [W] at F
  change (infinityScale g (t:ℂ))^(kinMInt a)*conj (f a w)=
    s a*((infinityScale g (t:ℂ))^(kinMInt a)*f a w)
  rw [F]
  ring

theorem chi_reality_germ(s:Vec4)(P:PhysicalRealitySigns s)(p:ℂ→Vec4)(R:RealGerm s p):
    RealGerm (-s) (fun w=>chiAction (p w)):=by
  filter_upwards [R] with t T
  intro a
  fin_cases a <;>simp [chiAction,T,P.2.1,P.2.2] <;>ring

#print axioms actual_P_flip
#print axioms real_infinity_scale_near_zero
#print axioms reduced_laurent_reality_germ
#print axioms chi_reality_germ
end AdS5CFT4.Perturbative.QSC.MixedQ
