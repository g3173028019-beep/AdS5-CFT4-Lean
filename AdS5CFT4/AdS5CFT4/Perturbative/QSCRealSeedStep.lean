import AdS5CFT4.Perturbative.QSCRealSlice
import AdS5CFT4.Perturbative.QSCParameterSeedStep
import Mathlib.Analysis.SpecificLimits.Basic

/-! The actual even coefficient solve preserves the
physical real/imaginary rows. The residual coefficient
reality is not assigned: it follows by evaluating the
true divided residual on real inverse rapidities and
taking its analytic limit at zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

def RealGerm(s:Vec4)(f:ℂ→Vec4):Prop:=
  ∀ᶠ (t:ℝ) in 𝓝 0,∀a:Fin 4,conj (f (t:ℂ) a)=s a*f (t:ℂ) a

theorem realGerm_zero(s:Vec4)(f:ℂ→Vec4)(G:RealGerm s f)(a:Fin 4)
    (F:ContinuousAt (fun w=>f w a) 0):conj (f 0 a)=s a*f 0 a:=by
  let v:ℝ→ℂ:=fun t=>f (t:ℂ) a
  have F0:ContinuousAt (fun w=>f w a) ((0:ℝ):ℂ):=by simpa using F
  have V:ContinuousAt v (0:ℝ):=F0.comp (f:=Complex.ofReal) (g:=fun w=>f w a) Complex.continuous_ofReal.continuousAt
  have A:=Complex.continuous_conj.continuousAt.tendsto.comp V.tendsto
  have B:=V.tendsto.const_mul (s a)
  apply tendsto_nhds_unique A
  apply B.congr'
  filter_upwards [G] with t T
  exact (T a).symm

theorem rem_reality_zero {s:Vec4}{p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S:ColumnSeed p r m h v k)(Sign:RowSigns s)(P:RealGerm s p)(R:RealGerm (-s) r)
    (B:Reality (-s) S.B)(M:∀a,conj (m a)=m a)(H:conj h=h)(a:Fin 4):
    conj (S.rem 0 a)=s a*S.rem 0 a:=by
  let t:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  have T:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have W:Tendsto (fun n:ℕ=>(t n:ℂ)) atTop (𝓝 0):=by simpa using T.ofReal
  have G:∀ᶠ n in atTop,conj (S.rem (t n:ℂ) a)=s a*S.rem (t n:ℂ) a:=by
    filter_upwards [T.eventually P,T.eventually R] with n N0 N1
    have J:=actual_residual_reality_real s p r S.B m h Sign B M H (t n) N0 (fun b=>by simpa using N1 b) a
    rw [S.factor,map_mul,map_pow,conj_ofReal] at J
    have Z:(t n:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold t;positivity)
    apply mul_left_cancel₀ (pow_ne_zero (2*k+1) Z)
    rw [J]
    ring
  have C:=((S.regular.2 a).continuousAt.tendsto.comp W)
  have A:=Complex.continuous_conj.continuousAt.tendsto.comp C
  have D:=C.const_mul (s a)
  exact tendsto_nhds_unique A (D.congr' (G.mono (fun _ N=>N.symm)))

def signedConj(s:Vec4)(x:Vec4):Vec4:=fun a=> -s a*conj (x a)

theorem coeff_signed_conj(s m A R:Vec4)(z:ℂ)(V:Vec4)(Sign:RowSigns s)
    (X:∀a,conj (A a)=s a*A a)(Y:∀a,conj (R a)= -s a*R a)
    (M:∀a,conj (m a)=m a)(Z:conj z=z):
    coeffOperator m A R z*ᵥsignedConj s V =signedConj s (coeffOperator m A R z*ᵥV):=by
  funext a
  unfold signedConj
  rw [coeffOperator_apply,coeffOperator_apply,map_sub,map_mul,map_sub,Z,M a,map_mul,map_mul,conj_I,X a,map_sum]
  simp_rw [map_mul,Y]
  have S: (∑b:Fin 4,R b*(-s b*conj (V b)))=(∑b:Fin 4,-s b*R b*conj (V b)):=by
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [S]
  ring_nf
  rw [show s a^2=1 by rw [pow_two,(Sign a).2]]
  ring

theorem real_solve_fixed(s m A R:Vec4)(z:ℂ)(x b:Vec4)(Sign:RowSigns s)
    (X:∀a,conj (A a)=s a*A a)(Y:∀a,conj (R a)= -s a*R a)
    (M:∀a,conj (m a)=m a)(Z:conj z=z)(N:det (coeffOperator m A R z)≠0)
    (E:coeffOperator m A R z*ᵥx= -I • b)(B:∀a,conj (b a)=s a*b a):
    ∀a,conj (x a)= -s a*x a:=by
  have C:signedConj s (-I • b)= -I • b:=by
    funext a
    unfold signedConj
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_neg,conj_I,neg_neg,B]
    calc
      _= -(s a*s a)*(I*b a):=by ring
      _=_:=by rw [(Sign a).2];ring
  have H:=coeff_signed_conj s m A R z x Sign X Y M Z
  rw [E,C,←E] at H
  have Q:=congrArg (fun w=> (coeffOperator m A R z)⁻¹*ᵥw) H
  simp only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr N),one_mulVec] at Q
  intro a
  have a0:=congrFun Q a
  change -s a*conj (x a)=x a at a0
  calc
    conj (x a)=(-s a)*(-s a*conj (x a)):=by
      rw [←mul_assoc,neg_mul_neg,(Sign a).2,one_mul]
    _=_:=by rw [a0]

#print axioms rem_reality_zero
#print axioms real_solve_fixed
end AdS5CFT4.Perturbative.QSC.MixedQ
