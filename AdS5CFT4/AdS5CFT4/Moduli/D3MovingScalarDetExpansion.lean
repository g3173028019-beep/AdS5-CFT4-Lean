import AdS5CFT4.Moduli.D3MovingScalarMetric

/-! Exact determinant factorization with a continuous quadratic
remainder, before extracting any time/spatial coefficients.
No truncation in background speed. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Real Filter
open scoped Topology BigOperators
open ProbeGrad (Mat Grad)

def baseInv(H v:ℝ):Mat:=diagonal (fun i=>if i=0 then -(slowFactor H v)⁻¹ else 1)

theorem base_det(H v:ℝ):(base H v).det= -slowFactor H v:=by
  simp [base,Matrix.det_diagonal,Fin.prod_univ_succ]

theorem base_inverse {H v:ℝ}(sp:0<slowFactor H v):base H v*baseInv H v=1:=by
  rw [base,baseInv,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    by_cases e:i=0 <;>simp [e,Matrix.one_apply,sp.ne']
  · simp [h,Matrix.one_apply]

def normCross(H v:ℝ)(Q:Grad):Mat:=baseInv H v*cross H v Q
def normQuad(H v:ℝ)(Q:Grad):Mat:=baseInv H v*quad H Q
def pertOp(H v ε:ℝ)(Q:Grad):Mat:=normCross H v Q+ε • normQuad H v Q

theorem actual_factor {H v:ℝ}(sp:0<slowFactor H v)(ε:ℝ)(Q:Grad):
    normMetric H v ε Q=base H v*(1+ε • pertOp H v ε Q):=by
  rw [actual_norm_expansion,pertOp,normCross,normQuad]
  simp only [Matrix.mul_add,Matrix.mul_smul,smul_add,smul_smul,Matrix.mul_one,←Matrix.mul_assoc,
    base_inverse sp,Matrix.one_mul,pow_two,add_assoc]

def normRemainder(H v ε:ℝ)(Q:Grad):ℝ:=
    slowFactor H v*((normQuad H v Q).trace+
      ((pertOp H v ε Q).trace^2-(pertOp H v ε Q*pertOp H v ε Q).trace)/2+
      ε*ProbeGrad.principalCubic (pertOp H v ε Q)+ε^2*(pertOp H v ε Q).det)

theorem literal_det_expansion {H v:ℝ}(sp:0<slowFactor H v)(ε:ℝ)(Q:Grad):
    -(normMetric H v ε Q).det=slowFactor H v+
      ε*(slowFactor H v*(normCross H v Q).trace)+ε^2*normRemainder H v ε Q:=by
  rw [actual_factor sp,Matrix.det_mul,base_det,ProbeGrad.exact_det_grad_polynomial]
  unfold normRemainder
  have E:(pertOp H v ε Q).trace=(normCross H v Q).trace+ε*(normQuad H v Q).trace:=by
    simp [pertOp,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  calc
    _=slowFactor H v*(1+ε*((normCross H v Q).trace+ε*(normQuad H v Q).trace)+
      ε^2*((pertOp H v ε Q).trace^2-(pertOp H v ε Q*pertOp H v ε Q).trace)/2+
      ε^3*ProbeGrad.principalCubic (pertOp H v ε Q)+ε^4*(pertOp H v ε Q).det):=by rw [←E];ring
    _=_:=by ring

theorem pertOp_cont(H v:ℝ)(Q:Grad):Continuous (fun ε=>pertOp H v ε Q):=by
  unfold pertOp
  fun_prop

theorem remainder_cont(H v:ℝ)(Q:Grad):Continuous (fun ε=>normRemainder H v ε Q):=by
  have C:=pertOp_cont H v Q
  have A:Continuous (fun ε=>(pertOp H v ε Q).trace):=C.matrix_trace
  have B:Continuous (fun ε=>(pertOp H v ε Q*pertOp H v ε Q).trace):=(C.mul C).matrix_trace
  have P:Continuous (fun ε=>ProbeGrad.principalCubic (pertOp H v ε Q)):=by
    unfold ProbeGrad.principalCubic
    exact continuous_finsetSum _ fun i _=>(C.matrix_submatrix i.succAbove i.succAbove).matrix_det
  have D:Continuous (fun ε=>(pertOp H v ε Q).det):=C.matrix_det
  unfold normRemainder
  apply Continuous.const_mul
  exact (((((A.pow 2).sub B).div_const 2).const_add (normQuad H v Q).trace).add
    (continuous_id.mul P)).add ((continuous_id.pow 2).mul D)

theorem remainder_zero(H v:ℝ)(Q:Grad):
    normRemainder H v 0 Q=slowFactor H v*((normQuad H v Q).trace+
      ((normCross H v Q).trace^2-(normCross H v Q*normCross H v Q).trace)/2):=by
  simp [normRemainder,pertOp]

#print axioms literal_det_expansion
#print axioms remainder_cont
end AdS5CFT4.Moduli.MovingScalar
