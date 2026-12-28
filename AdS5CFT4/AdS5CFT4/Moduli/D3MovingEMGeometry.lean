import AdS5CFT4.Moduli.D3MovingScalarCartan
import AdS5CFT4.Moduli.D3ProbeMixedDet

/-! Add an arbitrary worldvolume two-form with its physical
2πα′ factor to the original moving D3 induced Gram. Work at
a fixed background point, jointly varying all scalar gradients
and the electromagnetic field. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Real Filter
open scoped Topology BigOperators
open ProbeGrad (Mat Grad)

def fluxPart(H k:ℝ)(F:Mat):Mat:=(sqrt H*k) • F
def normFlux(H v k:ℝ)(F:Mat):Mat:=baseInv H v*fluxPart H k F

def jointNorm(H v k ε:ℝ)(Q:Grad)(F:Mat):Mat:=
    normMetric H v ε Q+ε • fluxPart H k F

def jointCross(H v k:ℝ)(Q:Grad)(F:Mat):Mat:=normCross H v Q+normFlux H v k F
def jointOp(H v k ε:ℝ)(Q:Grad)(F:Mat):Mat:=jointCross H v k Q F+ε • normQuad H v Q

theorem true_joint_metric {H:ℝ}(Hp:0<H)(v k ε:ℝ)(Q:Grad)(F:Mat):
    ProbeGrad.actualMixedMetric H 1 (perturbed v ε Q) ((k*ε) • F)=
      (sqrt H)⁻¹ • jointNorm H v k ε Q F:=by
  unfold ProbeGrad.actualMixedMetric jointNorm fluxPart
  rw [actual_induced_metric Hp,one_smul,smul_add,smul_smul,smul_smul]
  congr 1
  rw [show (sqrt H)⁻¹*ε*(sqrt H*k)=k*ε by field_simp [(sqrt_pos.mpr Hp).ne'] <;>ring]

theorem true_joint_det {H:ℝ}(Hp:0<H)(v k ε:ℝ)(Q:Grad)(F:Mat):
    -(ProbeGrad.actualMixedMetric H 1 (perturbed v ε Q) ((k*ε) • F)).det=
      -(jointNorm H v k ε Q F).det/H^2:=by
  rw [true_joint_metric Hp,Matrix.det_smul,Fintype.card_fin,inv_pow,
    show sqrt H^4=(sqrt H^2)^2 by ring,sq_sqrt Hp.le]
  ring

theorem joint_factor {H v:ℝ}(sp:0<slowFactor H v)(k ε:ℝ)(Q:Grad)(F:Mat):
    jointNorm H v k ε Q F=base H v*(1+ε • jointOp H v k ε Q F):=by
  unfold jointNorm jointOp jointCross normCross normFlux normQuad
  rw [actual_norm_expansion]
  simp only [Matrix.mul_add,Matrix.mul_smul,smul_add,smul_smul,Matrix.mul_one,←Matrix.mul_assoc,
    base_inverse sp,Matrix.one_mul,pow_two]
  abel

def jointRem(H v k ε:ℝ)(Q:Grad)(F:Mat):ℝ:=
    slowFactor H v*((normQuad H v Q).trace+
      ((jointOp H v k ε Q F).trace^2-(jointOp H v k ε Q F*jointOp H v k ε Q F).trace)/2+
      ε*ProbeGrad.principalCubic (jointOp H v k ε Q F)+ε^2*(jointOp H v k ε Q F).det)

theorem true_joint_expansion {H v:ℝ}(sp:0<slowFactor H v)(k ε:ℝ)(Q:Grad)(F:Mat):
    -(jointNorm H v k ε Q F).det=slowFactor H v+
      ε*(slowFactor H v*(jointCross H v k Q F).trace)+ε^2*jointRem H v k ε Q F:=by
  rw [joint_factor sp,Matrix.det_mul,base_det,ProbeGrad.exact_det_grad_polynomial]
  unfold jointRem
  have E:(jointOp H v k ε Q F).trace=(jointCross H v k Q F).trace+ε*(normQuad H v Q).trace:=by
    simp [jointOp,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  calc
    _=slowFactor H v*(1+ε*((jointCross H v k Q F).trace+ε*(normQuad H v Q).trace)+
      ε^2*((jointOp H v k ε Q F).trace^2-(jointOp H v k ε Q F*jointOp H v k ε Q F).trace)/2+
      ε^3*ProbeGrad.principalCubic (jointOp H v k ε Q F)+ε^4*(jointOp H v k ε Q F).det):=by rw [←E];ring
    _=_:=by ring

theorem jointOp_cont(H v k:ℝ)(Q:Grad)(F:Mat):Continuous (fun ε=>jointOp H v k ε Q F):=by
  unfold jointOp
  fun_prop

theorem jointRem_cont(H v k:ℝ)(Q:Grad)(F:Mat):Continuous (fun ε=>jointRem H v k ε Q F):=by
  have C:=jointOp_cont H v k Q F
  have A:Continuous (fun ε=>(jointOp H v k ε Q F).trace):=C.matrix_trace
  have B:Continuous (fun ε=>(jointOp H v k ε Q F*jointOp H v k ε Q F).trace):=(C.mul C).matrix_trace
  have P:Continuous (fun ε=>ProbeGrad.principalCubic (jointOp H v k ε Q F)):=by
    unfold ProbeGrad.principalCubic
    exact continuous_finsetSum _ fun i _=>(C.matrix_submatrix i.succAbove i.succAbove).matrix_det
  have D:Continuous (fun ε=>(jointOp H v k ε Q F).det):=C.matrix_det
  unfold jointRem
  apply Continuous.const_mul
  exact (((((A.pow 2).sub B).div_const 2).const_add (normQuad H v Q).trace).add
    (continuous_id.mul P)).add ((continuous_id.pow 2).mul D)

theorem jointRem_zero(H v k:ℝ)(Q:Grad)(F:Mat):
    jointRem H v k 0 Q F=slowFactor H v*((normQuad H v Q).trace+
      ((jointCross H v k Q F).trace^2-(jointCross H v k Q F*jointCross H v k Q F).trace)/2):=by
  simp [jointRem,jointOp]

#print axioms true_joint_det
#print axioms true_joint_expansion
#print axioms jointRem_cont
end AdS5CFT4.Moduli.MovingScalar
