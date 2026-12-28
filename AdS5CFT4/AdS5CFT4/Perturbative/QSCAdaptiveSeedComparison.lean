import AdS5CFT4.Perturbative.QSCAdaptivePowerBound
import AdS5CFT4.Perturbative.QSCAsymptoticJetUniqueness

/-! Compare actual finite asymptotic seeds of
different admissible adaptive orders. Restrict the
higher residual to a lower order without changing
its literal full matrix. The true nonresonant
recursion fixes all common Taylor coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open scoped Matrix.Norms.Operator Topology

def ColumnSeed.lowerOrder {p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}(S:ColumnSeed p r m h v k)
    (j:ℕ)(J:j≤k):ColumnSeed p r m h v j where
  B:=S.B
  analytic:=S.analytic
  atZero:=S.atZero
  rem:=fun w a=>w^(2*(k-j))*S.rem w a
  regular:=by
    refine ⟨?_,?_⟩
    · intro w
      funext a
      change (-w)^(2*(k-j))*S.rem (-w) a=w^(2*(k-j))*S.rem w a
      rw [S.regular.1 w]
      simp only [pow_mul,neg_sq]
    · intro a
      exact (analyticAt_id.pow _).mul (S.regular.2 a)
  factor:=by
    intro w a
    rw [S.factor,←mul_assoc,←pow_add]
    congr 2
    omega

def KinMatrixSeed.lowerOrder {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(j:ℕ)(J:j≤k):
    KinMatrixSeed p r d j:=⟨fun i=>(S.colSeeds i).lowerOrder j J⟩

theorem KinMatrixSeed.lower_matrix {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (j:ℕ)(J:j≤k): (S.lowerOrder j J).matrix=S.matrix:=rfl

theorem adaptive_seed_difference {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S T:KinMatrixSeed p r d k)
    (K:0<k)(D:4<d)(J:NonintegerDim d)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(L:∀a,p 0 a*r 0 a=kinProducts d a):
    ∃G:ℂ→Mat4,ContinuousAt G 0 ∧ ∀w,T.matrix w-S.matrix w=w^(2*k) • G w:=by
  classical
  have N(i:Fin 4)(n:ℕ)(N0:0<n)(N1:n<k):det (coeffOperator kinM (p 0) (r 0) (kinH d i-2*(n:ℂ)))≠0:=
    coeffOperator_det kinM (kinH d) (p 0) (r 0) (kinLeading (p 0) d)
      (kin_leading_det_all _ _ d D L) (kin_leading_matrix_all _ _ d D L) _
      (kinH_even_nonresonant_all d D J n N0 i)
  have A(i:Fin 4):∃G:ℂ→Vec4,EvenAnalytic G ∧
      ∀w a,(T.colSeeds i).B w a-(S.colSeeds i).B w a=w^(2*k)*G w a:=by
    have M:=seed_difference_to_order (T.colSeeds i) (S.colSeeds i) P R (N i) (k-1) (by omega)
    rw [show k-1+1=k by omega] at M
    exact M
  choose G GA E using A
  let W:ℂ→Mat4:=fun w a i=>G i w a
  have C:ContinuousAt W 0:=by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro i
    exact ((GA i).2 a).continuousAt
  exact ⟨W,C,fun w=>by ext a i;exact E i w a⟩

theorem adaptive_seed_relative_bound {p r:ℂ→Vec4}{d:ℝ}{q k j:ℕ}
    (S:KinMatrixSeed p r d k)(T:KinMatrixSeed p r d j)(B:SeedBounds S)
    (G:ℂ→Mat4)(K:∀w,T.matrix w-S.matrix w=w^(2*adaptiveOrder q) • G w)
    (D:4<d)(Q:ChargeCap d q)(z:ℂ)(Z:High B.radius z)(M:ℝ)(H:‖G z⁻¹‖≤M):
    ‖(S.full z)⁻¹*T.full z-1‖≤B.cap*M/‖z‖^(2*q+8):=by
  have C0:0≤B.cap:=by linarith [B.cap_one]
  have M0:0≤M:=(norm_nonneg _).trans H
  have Z0:‖z‖≠0:=by linarith [high_norm _ _ Z]
  have N:=high_nonzero _ _ Z
  have N0:=high_full_seed_det S B z Z
  have B0:=B.invBound z⁻¹ (high_reciprocal _ B.radius_pos _ Z)
  have A:=full_seed_inverse_adaptive S z q D Q (high_norm _ _ Z) B0.1 B.cap B0.2
  have F:T.full z-S.full z=
      powerDiag z (fun a=> -kinM a)*(z⁻¹^(2*adaptiveOrder q) • G z⁻¹)*powerDiag z (kinH d):=by
    unfold KinMatrixSeed.full
    rw [←sub_mul,←mul_sub,K]
  obtain ⟨_,L,R,_⟩:=kin_adaptive_diag z d q D Q (high_norm _ _ Z)
  have T0:‖T.full z-S.full z‖≤M/‖z‖^(4*q+8):=by
    rw [F]
    calc
      _≤‖powerDiag z (fun a=> -kinM a)‖*‖z⁻¹^(2*adaptiveOrder q) • G z⁻¹‖*‖powerDiag z (kinH d)‖:=physical_norm_mul3 _ _ _
      _≤‖z‖^q*((‖z‖^(2*adaptiveOrder q))⁻¹*M)*‖z‖^q:=by
        rw [norm_smul,norm_pow,norm_inv,inv_pow]
        exact mul_le_mul (mul_le_mul L (mul_le_mul_of_nonneg_left H (by positivity)) (by positivity) (by positivity)) R (by positivity) (by positivity)
      _=_:=by
        rw [show 2*adaptiveOrder q=q+q+(4*q+8) by unfold adaptiveOrder;omega,pow_add,pow_add]
        field_simp <;>ring
  rw [show (S.full z)⁻¹*T.full z-1=(S.full z)⁻¹*(T.full z-S.full z) by
    rw [mul_sub,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr N0)]]
  calc
    _≤‖(S.full z)⁻¹‖*‖T.full z-S.full z‖:=norm_mul_le _ _
    _≤B.cap*‖z‖^(2*q)*(M/‖z‖^(4*q+8)):=mul_le_mul A T0 (norm_nonneg _) (by positivity)
    _=_:=by rw [show 4*q+8=2*q+(2*q+8) by omega,pow_add];field_simp <;>ring

#print axioms adaptive_seed_difference
#print axioms adaptive_seed_relative_bound
end AdS5CFT4.Perturbative.QSC.MixedQ
