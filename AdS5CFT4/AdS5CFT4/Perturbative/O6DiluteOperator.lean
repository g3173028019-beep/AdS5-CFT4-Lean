import AdS5CFT4.Perturbative.O6DiluteKernel
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Ring.Units

/-! The actual rescaled TBA operator on continuous functions over the
compact Fermi rapidity interval [-1,1], θ=B x. Unlike a discretized
matrix or an assumed Fredholm solution this operator incorporates the
genuine continuum measure and admits a uniform operator-norm bound. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
abbrev Domain:=Icc (-1:ℝ) 1
abbrev H:=C(Domain,ℝ)
abbrev L:=H→L[ℝ]H
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

theorem real_domain_volume:volume (Set.univ:Set Domain)=2:=by
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet,Real.volume_Icc]
  norm_num

local instance finiteDomain:IsFiniteMeasure (volume:Measure Domain):=⟨by rw [real_domain_volume];norm_num⟩

theorem domain_mass:(volume:Measure Domain).real univ=2:=by rw [measureReal_def,real_domain_volume];norm_num

def applyKernel(B:ℝ)(f:H)(x:Domain):ℝ:=
  B*∫y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))*f y

theorem cap_pos:0<cap:=by unfold cap;positivity

theorem continuous_integrand(B:ℝ)(f:H)(x:Domain):
    Continuous (fun y:Domain=>kernel (B*((x:ℝ)-(y:ℝ)))*f y):=
  (kernel_cont.comp (by fun_prop)).mul f.continuous

theorem integrand_L1(B:ℝ)(f:H)(x:Domain):
    Integrable (fun y:Domain=>kernel (B*((x:ℝ)-(y:ℝ)))*f y):=
  (continuous_integrand B f x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integ_bound(B:ℝ)(f:H)(x y:Domain):
    ‖kernel (B*((x:ℝ)-(y:ℝ)))*f y‖≤cap*‖f‖:=by
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (actual_cap _) (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) cap_pos.le

theorem operator_cont(B:ℝ)(f:H):Continuous (applyKernel B f):=by
  unfold applyKernel
  apply continuous_const.mul
  apply continuous_of_dominated (bound:=fun _ :Domain=>cap*‖f‖)
  · intro x;exact (integrand_L1 B f x).aestronglyMeasurable
  · intro x;exact ae_of_all _ (integ_bound B f x)
  · exact integrable_const _
  · apply ae_of_all
    intro y
    exact (kernel_cont.comp (by fun_prop)).mul continuous_const

def kernelMap(B:ℝ)(f:H):H:=⟨applyKernel B f,operator_cont B f⟩

theorem operator_bound(B:ℝ)(f:H):
    ‖kernelMap B f‖≤(2 * |B|  * cap)*‖f‖:=by
  apply (ContinuousMap.norm_le _ (by positivity [cap_pos])).2
  intro x
  change ‖applyKernel B f x‖≤_
  unfold applyKernel
  rw [norm_mul,Real.norm_eq_abs]
  have E:=norm_integral_le_of_norm_le_const
      (μ:=(volume:Measure Domain)) (ae_of_all _ (integ_bound B f x))
  rw [domain_mass] at E
  calc _≤|B| * (cap*‖f‖*2):=mul_le_mul_of_nonneg_left E (abs_nonneg B)
       _=_:=by ring

def kernelLinear(B:ℝ):H→ₗ[ℝ]H where
  toFun:=kernelMap B
  map_add' f g:=by
    ext x
    change applyKernel B (f+g) x=applyKernel B f x+applyKernel B g x
    unfold applyKernel
    simp only [ContinuousMap.add_apply,mul_add]
    rw [integral_add (integrand_L1 B f x) (integrand_L1 B g x),mul_add]
  map_smul' c f:=by
    ext x
    change applyKernel B (c•f) x=c*applyKernel B f x
    unfold applyKernel
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    simp_rw [show ∀y:Domain,kernel (B*((x:ℝ)-(y:ℝ)))*(c*f y)=c*(kernel (B*((x:ℝ)-(y:ℝ)))*f y) from fun y=>by ring,
      integral_const_mul]
    ring

def op(B:ℝ):L:=(kernelLinear B).mkContinuous (2 * |B|  * cap) (operator_bound B)

theorem op_norm(B:ℝ):‖op B‖≤2 * |B|  * cap:=
  LinearMap.mkContinuous_norm_le _ (by positivity [cap_pos]) _

theorem op_eval(B:ℝ)(f:H)(x:Domain):(op B) f x=applyKernel B f x:=rfl

def drive(m B:ℝ):H:=⟨fun x=>m*cosh (B*(x:ℝ)),by fun_prop⟩

#print axioms op_norm
#print axioms op_eval
end AdS5CFT4.Perturbative.O6Dilute
