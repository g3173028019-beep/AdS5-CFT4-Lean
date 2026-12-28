import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import AdS5CFT4.Gauge.UniformRadialAnalytic
import AdS5CFT4.Gauge.FuchsTaylorInverse
/-! Pointwise continuous linear evolution on a compact
parameter space. The operator really acts on C(K,E), and
its uniformly invertible Fuchs shifts are actual operators
on that Banach space, not unrelated pointwise inverses. -/
noncomputable section
namespace AdS5CFT4.Gauge.UniformRadial
open Real Complex Set Filter
open AdS5CFT4.Gauge.FuchsTaylor
variable {K E:Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
def familyApply(A:C(K,End E))(v:C(K,E)):C(K,E):=
  ⟨fun q=>A q (v q),A.continuous.clm_apply v.continuous⟩
theorem family_apply_norm(A:C(K,End E))(v:C(K,E)):‖familyApply A v‖≤‖A‖*‖v‖:=by
  apply (ContinuousMap.norm_le (familyApply A v) (by positivity)).mpr
  intro q
  exact ((A q).le_opNorm (v q)).trans
    (mul_le_mul (ContinuousMap.norm_coe_le_norm A q) (ContinuousMap.norm_coe_le_norm v q) (norm_nonneg (v q)) (norm_nonneg A))
def familyLinear(A:C(K,End E)):C(K,E)→ₗ[ℂ]C(K,E) where
  toFun:=familyApply A
  map_add' a b:=by ext q;exact (A q).map_add (a q) (b q)
  map_smul' c a:=by ext q;exact (A q).map_smul c (a q)
def familyOp(A:C(K,End E)):End C(K,E):=(familyLinear A).mkContinuous ‖A‖ (family_apply_norm A)
theorem family_op_read(A:C(K,End E))(v:C(K,E))(q:K):familyOp A v q=A q (v q):=rfl
theorem family_op_bound(A:C(K,End E)):‖familyOp A‖≤‖A‖:=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (family_apply_norm A)
def familyOpLin:C(K,End E)→ₗ[ℂ]End C(K,E) where
  toFun:=familyOp
  map_add' A B:=by ext v q;rfl
  map_smul' c A:=by ext v q;rfl
def familyOpCLM:C(K,End E)→L[ℂ]End C(K,E):=
  (familyOpLin (K:=K) (E:=E)).mkContinuous 1 (fun A:C(K,End E)=>by change ‖familyOp A‖≤1*‖A‖;rw [one_mul];exact family_op_bound A)
theorem family_op_shift_read(A:C(K,End E))(n:ℕ)(v:C(K,E))(q:K):
    FuchsTaylor.shift (familyOp A) n v q=FuchsTaylor.shift (A q) n (v q):=rfl
variable [CompleteSpace E]
theorem family_inverse_cont{A:C(K,End E)}(U:∀q,IsUnit (A q)):
    Continuous (fun q=>Ring.inverse (A q)):=by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨a,ha⟩:=U q
  have H:ContinuousAt Ring.inverse (A q):=by
    rw [←ha]
    exact (analyticAt_inverse (𝕜:=ℂ) a).continuousAt
  exact H.comp A.continuous.continuousAt
def familyInverse(A:C(K,End E))(U:∀q,IsUnit (A q)):C(K,End E):=
  ⟨fun q=>Ring.inverse (A q),family_inverse_cont U⟩
theorem family_op_unit(A:C(K,End E))(U:∀q,IsUnit (A q)):IsUnit (familyOp A):=by
  let B:=familyInverse A U
  have L:familyOp A*familyOp B=1:=by
    ext v q
    change A q (Ring.inverse (A q) (v q))=v q
    exact congrArg (fun F:End E=>F (v q)) (Ring.mul_inverse_cancel _ (U q))
  have R:familyOp B*familyOp A=1:=by
    ext v q
    change Ring.inverse (A q) (A q (v q))=v q
    exact congrArg (fun F:End E=>F (v q)) (Ring.inverse_mul_cancel _ (U q))
  exact ⟨⟨_,_,L,R⟩,rfl⟩
theorem family_op_shift_unit(A:C(K,End E))(n:ℕ)(U:∀q,IsUnit (FuchsTaylor.shift (A q) n)):
    IsUnit (FuchsTaylor.shift (familyOp A) n):=by
  let S:C(K,End E):=(n:ℂ) • 1-A
  have V:familyOp S=FuchsTaylor.shift (familyOp A) n:=by ext v q;rfl
  rw [←V]
  exact family_op_unit S U
#print axioms family_op_shift_unit
end AdS5CFT4.Gauge.UniformRadial
