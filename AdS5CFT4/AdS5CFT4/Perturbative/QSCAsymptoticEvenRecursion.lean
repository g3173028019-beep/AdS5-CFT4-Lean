import AdS5CFT4.Perturbative.QSCAsymptoticResidualFactors

/-! Construct genuine arbitrarily high *finite* even
asymptotic approximants of the physical QSC equation.
The residual is exactly w^(2k+1) times an analytic
even function, not a formal truncation. The order-k
linear solve is forced by the physical charge matrix
and only requires nonresonant even exponent differences. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

structure ColumnSeed(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(k:ℕ) where
  B:ℂ→Vec4
  analytic:EvenAnalytic B
  atZero:B 0=v
  rem:ℂ→Vec4
  regular:EvenAnalytic rem
  factor:∀w a,actualResidual p r m h B w a=w^(2*k+1)*rem w a

theorem seed_first(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(V:coeffOperator m (p 0) (r 0) h*ᵥv=0):
    Nonempty (ColumnSeed p r m h v 1):=by
  obtain ⟨G,A,J,K⟩:=correction_factor p r m h v 0 P R
  have Z:G 0=0:=by
    funext a
    rw [K a,Nat.cast_zero,sub_zero,V,Pi.zero_apply,mul_zero]
  obtain ⟨T,B,HT⟩:=vector_even_factor_two G A Z
  refine ⟨⟨fun _=>v,constant_even_analytic v,rfl,T,B,?_⟩⟩
  intro w a
  rw [actual_constant_residual,J,HT]
  ring

theorem seed_next(p r:ℂ→Vec4)(m:Vec4)(h:ℂ)(v:Vec4)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (k:ℕ)(K:0<k)(S:ColumnSeed p r m h v k)
    (solve:∀b:Vec4,∃x,coeffOperator m (p 0) (r 0) (h-2*(k:ℂ))*ᵥx=b):
    Nonempty (ColumnSeed p r m h v (k+1)):=by
  obtain ⟨x,H⟩:=solve (-I • S.rem 0)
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
  refine ⟨⟨fun w a=>S.B w a+w^(2*k)*x a,vector_even_monomial _ S.analytic _ _,?_,G,B,?_⟩⟩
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

theorem seed_arbitrary_orders(p r:ℂ→Vec4)(m hs:Vec4)(C:Mat4)(h:ℂ)(v:Vec4)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(N:det C≠0)
    (E:exponentMatrix m (p 0) (r 0)*C=C*diagonal hs)
    (V:coeffOperator m (p 0) (r 0) h*ᵥv=0)
    (NR:∀k:ℕ,0<k→∀j,h-2*(k:ℂ)≠hs j)(t:ℕ):
    Nonempty (ColumnSeed p r m h v (t+1)):=by
  induction t with
  | zero =>exact seed_first p r m h v P R V
  | succ t ih =>
    obtain ⟨S⟩:=ih
    exact seed_next p r m h v P R (t+1) (by omega) S
      (coeffOperator_solve m hs (p 0) (r 0) C N E _ (NR _ (by omega)))

#print axioms seed_first
#print axioms seed_next
#print axioms seed_arbitrary_orders
end AdS5CFT4.Perturbative.QSC.MixedQ
