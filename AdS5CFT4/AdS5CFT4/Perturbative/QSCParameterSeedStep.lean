import AdS5CFT4.Perturbative.QSCAsymptoticEvenRecursion

/-! Expose the actual fixed polynomial coefficient
chosen in each finite even asymptotic step. This is
needed when the P data themselves depend on physical
trial parameters: no arbitrary choice of the new
polynomial is permitted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false
theorem seed_first_exact(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(V:coeffOperator m (p 0) (r 0) h*ᵥv=0):
    ∃S:ColumnSeed p r m h v 1,S.B=fun _=>v:=by
  obtain ⟨G,A,J,K⟩:=correction_factor p r m h v 0 P R
  have Z:G 0=0:=by
    funext a
    rw [K a,Nat.cast_zero,sub_zero,V,Pi.zero_apply,mul_zero]
  obtain ⟨T,B,HT⟩:=vector_even_factor_two G A Z
  refine ⟨⟨fun _=>v,constant_even_analytic v,rfl,T,B,?_⟩,rfl⟩
  intro w a
  rw [actual_constant_residual,J,HT]
  ring

theorem seed_next_exact(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (k:ℕ)(K:0<k)(S:ColumnSeed p r m h v k)
    (x:Vec4)(H:coeffOperator m (p 0) (r 0) (h-2*(k:ℂ))*ᵥx= -I • S.rem 0):
    ∃T:ColumnSeed p r m h v (k+1),T.B=fun w a=>S.B w a+w^(2*k)*x a:=by
  obtain ⟨J,A,F,K0⟩:=correction_factor p r m h x (2*k) P R
  have H0:∀a,J 0 a= -S.rem 0 a:=by
    intro a
    rw [K0 a,Nat.cast_mul,Nat.cast_ofNat,H,Pi.smul_apply,smul_eq_mul]
    ring_nf
    simp [I_sq] <;>ring
  let T:=fun w:ℂ=>S.rem w+J w
  have HT:EvenAnalytic T:=vector_even_add _ _ S.regular A
  have T0:T 0=0:=by
    funext a
    change S.rem 0 a+J 0 a=0
    rw [H0,add_neg_cancel]
  obtain ⟨G,B,G0⟩:=vector_even_factor_two T HT T0
  refine ⟨⟨fun w a=>S.B w a+w^(2*k)*x a,vector_even_monomial _ S.analytic _ _,?_,G,B,?_⟩,rfl⟩
  · funext a
    have N:2*k≠0:=Nat.mul_ne_zero (by norm_num) K.ne'
    simp [zero_pow N,S.atZero]
  · intro w a
    have U:actualResidual p r m h (fun w a=>S.B w a+w^(2*k)*x a) w a=
        w^(2*k+1)*T w a:=by
      rw [actualResidual_add,S.factor,F]
      change w^(2*k+1)*S.rem w a+w^(2*k)*(w*J w a)=w^(2*k+1)*(S.rem w a+J w a)
      rw [pow_succ]
      ring
    rw [U,G0,show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
    ring


#print axioms seed_first_exact
#print axioms seed_next_exact
end AdS5CFT4.Perturbative.QSC.MixedQ
