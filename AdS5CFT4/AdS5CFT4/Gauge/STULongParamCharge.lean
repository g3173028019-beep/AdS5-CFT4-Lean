import AdS5CFT4.Gauge.STULongNeutralEvans
import AdS5CFT4.Gauge.UniformRadialAnalytic
/-! A real one-parameter path of genuinely unequal regular
STU branes Q=(q,2q,3q), h=1, 0≤q≤1/10. The square root
electric charge is continuous at neutral; no analyticity in
the charge parameter is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.UniformRadial
open scoped Topology
abbrev ParamQ:=Icc (0:ℝ) (1/10)
instance paramCompact:CompactSpace ParamQ:=isCompact_iff_compactSpace.mp isCompact_Icc
def paramQ(q:ParamQ):Charge:=![q.val,2*q.val,3*q.val]
def paramZero:ParamQ:=⟨0,by norm_num⟩
theorem param_zero: paramQ paramZero=0:=by funext i;fin_cases i <;>norm_num [paramQ,paramZero]
theorem param_charge_pos(q:ParamQ)(i:N):0≤paramQ q i:=by
  have H:=q.property.1
  fin_cases i <;>norm_num [paramQ] <;>positivity
theorem param_temp_pos(q:ParamQ):0<2+STUTensor.s1 (paramQ q) 1-STUTensor.s3 (paramQ q) 1:=by
  have A:=q.property.1
  have B:=q.property.2
  norm_num [STUTensor.s1,STUTensor.s3,STUTensor.a,paramQ]
  have K:q.val^3≤(1/10:ℝ)^3:=pow_le_pow_left₀ A B _
  nlinarith
theorem param_distinct(q:ParamQ)(Qp:0<q.val):Pairwise (fun i j:N=>paramQ q i≠paramQ q j):=by
  intro i j N
  fin_cases i <;>fin_cases j <;>simp_all [paramQ] <;>linarith
theorem param_q_cont(i:N):Continuous (fun q:ParamQ=>paramQ q i):=by
  fin_cases i <;>simp [paramQ] <;>fun_prop
theorem param_m_cont:Continuous (fun q:ParamQ=>horizonM (paramQ q) 1):=by
  have C (i:N):=param_q_cont i
  unfold horizonM Moduli.STU.P Moduli.STU.B
  rw [show (1:ℝ)^2=1 by norm_num]
  fun_prop
theorem param_ν_cont:Continuous (fun q:ParamQ=>horNu (paramQ q) 1 2):=by
  have P:Continuous (fun q:ParamQ=>pPoly (paramQ q) 1):=by
    have C (i:N):=param_q_cont i
    unfold pPoly Moduli.STU.P Moduli.STU.B
    fun_prop
  have A:Continuous (fun q:ParamQ=>horizonA (paramQ q) 1 1):=by
    have C (i:N):=param_q_cont i
    have M:=param_m_cont
    unfold horizonA qSum qPair
    fun_prop
  have NA (q:ParamQ):horizonA (paramQ q) 1 1≠0:=(horizonA_pos (by norm_num) (param_charge_pos q) (param_temp_pos q)).ne'
  unfold horNu
  fun_prop (disch:=exact NA _)
#print axioms param_temp_pos
#print axioms param_ν_cont
end AdS5CFT4.Gauge.STULongDual
