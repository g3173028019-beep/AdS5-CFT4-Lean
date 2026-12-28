import AdS5CFT4.Perturbative.QSCAsymptoticEvenJet

/-! Two actual even normalized seeds with the same
leading data and residual order 2k+1 agree through
all preceding powers. This is a uniqueness theorem for
genuine analytic functions, not merely for a chosen
coefficient recursion. Every next coefficient vanishes
by the original nonresonant physical jet operator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped Topology

theorem even_vector_sub(B C:ℂ  →  Vec4)(A:EvenAnalytic B)(D:EvenAnalytic C):
    EvenAnalytic (fun w => B w-C w):=by
  refine ⟨fun w => by dsimp only;rw [A.1 w,D.1 w],fun a => (A.2 a).sub (D.2 a)⟩

theorem seed_difference_residual {p r:ℂ  →  Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S T:ColumnSeed p r m h v k)(w:ℂ)(a:Fin 4):
    actualResidual p r m h (fun z b => S.B z b-T.B z b) w a=
      w^(2*k+1)*(S.rem w a-T.rem w a):=by
  rw [actualResidual_linear_sub,S.factor,T.factor,mul_sub]

theorem residual_zero_at_zero(p r B:ℂ  →  Vec4)(m:Vec4)(h:ℂ)(a:Fin 4):
    actualResidual p r m h B 0 a=0:=by
  unfold actualResidual symResidual shiftedField wShift
  simp

theorem divided_difference_residual {p r:ℂ  →  Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S T:ColumnSeed p r m h v k)(n:ℕ)(K:n≤k)(B:ℂ  →  Vec4)
    (J:∀w a,S.B w a-T.B w a=w^(2*n)*B w a)(a:Fin 4):
    (fun w => actualResidual p r m (h-2*(n:ℂ)) B w a)=ᶠ[𝓝 0]
      (fun w => w^(2*(k-n)+1)*(S.rem w a-T.rem w a)):=by
  have EQ:(fun w b => S.B w b-T.B w b)=(fun w b => w^(2*n)*B w b):=by funext w b;exact J w b
  filter_upwards [local_half_denominators] with w W
  by_cases Z:w=0
  · subst w
    rw [residual_zero_at_zero,zero_pow (by omega),zero_mul]
  · have A:=seed_difference_residual S T w a
    rw [EQ,actualResidual_general_monomial p r m h B (2*n) w W.1 W.2] at A
    push_cast at A
    have E:2*k+1=2*n+(2*(k-n)+1):=by omega
    rw [E,pow_add,mul_assoc] at A
    exact mul_left_cancel₀ (pow_ne_zero _ Z) A

theorem seed_difference_step {p r:ℂ  →  Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S T:ColumnSeed p r m h v k)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (n:ℕ)(K:n<k)(B:ℂ  →  Vec4)(A:EvenAnalytic B)
    (J:∀w a,S.B w a-T.B w a=w^(2*n)*B w a)
    (N:det (coeffOperator m (p 0) (r 0) (h-2*(n:ℂ)))≠0):
    ∃C:ℂ  →  Vec4,EvenAnalytic C ∧ ∀w a,S.B w a-T.B w a=w^(2*(n+1))*C w a:=by
  let L:=coeffOperator m (p 0) (r 0) (h-2*(n:ℂ))
  have Z:∀a,(L*ᵥB 0) a=0:=by
    intro a
    let F:ℂ  →  ℂ:=fun w => S.rem w a-T.rem w a
    have FA:AnalyticAt ℂ F 0:=(S.regular.2 a).sub (T.regular.2 a)
    let m0:=2*(k-n)+1
    have M2:2≤m0:=by unfold m0;omega
    have M0:m0≠0:=by omega
    have M1:m0-1≠0:=by omega
    have PD:HasDerivAt (fun w:ℂ => w^m0) 0 0:=by
      have H:=hasDerivAt_pow m0 (0:ℂ)
      simpa [zero_pow M1] using H
    have H:HasDerivAt (fun w:ℂ => w^m0*F w) 0 0:=by
      simpa [zero_pow M0] using PD.fun_mul FA.differentiableAt.hasDerivAt
    have HD:HasDerivAt (fun w => actualResidual p r m (h-2*(n:ℂ)) B w a) 0 0:=
      H.congr_of_eventuallyEq (divided_difference_residual S T n K.le B J a)
    have E:=residual_constant_plus p r m (h-2*(n:ℂ)) B P R A a
    have J0:(-I)*(L*ᵥB 0) a=0:=E.unique HD
    exact (mul_eq_zero.mp J0).resolve_left (neg_ne_zero.mpr I_ne_zero)
  have U:L*ᵥB 0=0:=by funext a;exact Z a
  have Z0:B 0=0:=by
    have E:=congrArg (fun c:Vec4 => L⁻¹*ᵥc) U
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr N),one_mulVec,mulVec_zero] at E
    exact E
  obtain ⟨C,CA,fac⟩:=vector_even_factor_two B A Z0
  refine ⟨C,CA,?_⟩
  intro w a
  rw [J,fac,show 2*(n+1)=2*n+2 by omega,pow_add]
  ring

theorem seed_difference_to_order {p r:ℂ  →  Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (S T:ColumnSeed p r m h v k)(P:EvenAnalytic p)(R:EvenAnalytic r)
    (NR:∀n:ℕ,0<n → n<k → det (coeffOperator m (p 0) (r 0) (h-2*(n:ℂ)))≠0)
    (l:ℕ)(K:l<k):
    ∃B:ℂ  →  Vec4,EvenAnalytic B ∧ ∀w a,S.B w a-T.B w a=w^(2*(l+1))*B w a:=by
  induction l with
  | zero => 
    have Z:(fun w => S.B w-T.B w) 0=0:=by change S.B 0-T.B 0=0;rw [S.atZero,T.atZero,sub_self]
    obtain ⟨B,A,H⟩:=vector_even_factor_two _ (even_vector_sub _ _ S.analytic T.analytic) Z
    exact ⟨B,A,by simpa using H⟩
  | succ l ih => 
    obtain ⟨B,A,H⟩:=ih (by omega)
    exact seed_difference_step S T P R (l+1) K B A H (NR _ (by omega) K)

#print axioms divided_difference_residual
#print axioms seed_difference_to_order
end AdS5CFT4.Perturbative.QSC.MixedQ
