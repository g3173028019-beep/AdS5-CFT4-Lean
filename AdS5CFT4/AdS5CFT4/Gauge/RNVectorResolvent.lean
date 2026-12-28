import AdS5CFT4.Gauge.RadialRatio
import AdS5CFT4.Gauge.RDiffusionResolvent
import AdS5CFT4.Gauge.RNVectorStatic

/-! # The horizon-to-boundary holomorphic family, finite-density RN5 vector
κ=a²L²/(3H⁶) lies in [0,2) on exactly the nonextremal branch.
Factor the homogeneous Maxwell solution A(x)=U(x)Y(x), x=H/r,
U=1−βx², β=3κ/[2(1+κ)]. After integration from the EF horizon, the
derivative of Y is given by an inverse bounded perturbation of identity.
Both endpoints belong to the same Banach space. No low-frequency exchange
with a horizon or ultraviolet limit is presumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter
open RDiff (mBy)
open BulkSound (S EndS rightOp primitive)
open ShearVolterra (Seg)
open scoped Topology ContDiff
structure Params where
  k:ℝ
  lo:0≤k
  hi:k<2
def beta (p:Params):=3*p.k/(2*(1+p.k))
theorem beta_range (p:Params):0≤beta p ∧ beta p<1:=by
  have d:0<2*(1+p.k):=by linarith [p.lo]
  unfold beta;constructor
  · exact div_nonneg (by linarith [p.lo]) d.le
  · rw [div_lt_one d];linarith [p.hi]
def U (p:Params) (x:ℝ):=1-beta p*x^2
def B (p:Params) (x:ℝ):=(1+x)*(1+x^2-p.k*x^4)
def h (p:Params) (x:ℝ):=1-(1+p.k)*x^4+p.k*x^6
theorem exterior (p:Params) {x:ℝ} (px:x∈Icc 0 1):
    0<U p x ∧ 0<B p x ∧ h p x=(1-x)*B p x:=by
  have x2:x^2≤1:=by nlinarith [sq_nonneg (x-1),mul_nonneg (sub_nonneg.mpr px.2) (by linarith [px.1] : 0≤1+x)]
  have x4:x^4≤x^2:=by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr x2)]
  obtain ⟨b0,b1⟩:=beta_range p
  have q:=mul_le_mul_of_nonneg_left x2 b0
  have v:0<1+x^2-p.k*x^4:=by
    by_cases z:x=0
    · simp [z]
    · have xn:0<x^2:=sq_pos_of_ne_zero z
      nlinarith [mul_le_mul_of_nonneg_left x4 p.lo,mul_lt_mul_of_pos_right p.hi xn]
  exact ⟨by unfold U;linarith, mul_pos (by linarith [px.1]) v, by unfold h B;ring⟩
def uMap (p:Params):S:=⟨fun x=>(U p x:ℂ),by unfold U;fun_prop⟩
def invU (p:Params):S:=⟨fun x=>(U p x:ℂ)⁻¹,by
  apply Continuous.inv₀ (uMap p).continuous;intro x;exact ofReal_ne_zero.mpr (exterior p x.property).1.ne'⟩
def invB (p:Params):S:=⟨fun x=>(B p x:ℂ)⁻¹,by
  apply Continuous.inv₀;unfold B;fun_prop
  intro x;exact ofReal_ne_zero.mpr (exterior p x.property).2.1.ne'⟩
def numerator (p:Params) (x:ℝ):=1+2*beta p*x-(beta p)^2*x*(1+x+x^2)
theorem fact (p:Params) (x:ℝ):U p x^2-x*U p 1^2=(1-x)*numerator p x:=by
  unfold U numerator;ring
def kick (p:Params):S:=invB p*(invU p)^2*⟨fun x=>(numerator p x:ℂ),by unfold numerator;fun_prop⟩
def kernel (p:Params):EndS:= -(mBy (invB p)).comp (rightOp 0 +
  (mBy ((invU p)^2)).comp ((RadialRatio.op 1).comp (mBy ((uMap p)^2))))
def good (p:Params) (l:ℂ):Prop:=IsUnit (1-l•kernel p)
def slope (p:Params) (l:ℂ):S:=Ring.inverse (1-l•kernel p) (l•kick p)
def profile (p:Params) (l:ℂ):S:=uMap p*(1+primitive (slope p l))
def source (p:Params) (l:ℂ):ℂ:=profile p l VectorShear.zero
private instance : IsBoundedSMul ℂ EndS := IsBoundedSMul.of_norm_smul_le (fun c X=>ContinuousLinearMap.opNorm_smul_le c X)
theorem fixed (p:Params) {l:ℂ} (hg:good p l):slope p l=l•kick p+l•kernel p (slope p l):=by
  have z:=congrArg (fun A:EndS=>A (l•kick p)) (Ring.mul_inverse_cancel (1-l•kernel p) hg)
  change slope p l-l•kernel p (slope p l)=l•kick p at z
  exact sub_eq_iff_eq_add.mp z
theorem good0 (p:Params):good p 0:=by
  have e:(1:EndS)-(0:ℂ)•kernel p=1:=by ext X x;change X x-0*_=X x;ring
  rw [good,e];exact isUnit_one
private theorem kernel_smooth (p:Params) (l:ℂ):
    ContDiffAt ℂ ω (fun z:ℂ=>(1:EndS)-z•kernel p) l:=contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)
theorem near_zero (p:Params):∀ᶠ l:ℂ in 𝓝 0,good p l:=by
  exact (kernel_smooth p 0).continuousAt.tendsto.eventually ((Units.isOpen (R:=EndS)).mem_nhds (show (1:EndS)-(0:ℂ)•kernel p∈{x:EndS|IsUnit x} from good0 p))
theorem analytic_slope (p:Params) {l:ℂ} (hg:good p l):ContDiffAt ℂ ω (slope p) l:=by
  have iu:IsUnit ((1:EndS)-l•kernel p):=hg
  have iv:ContDiffAt ℂ ω (@Ring.inverse EndS _) (↑iu.unit:EndS):=(analyticAt_inverse (A:=EndS) (𝕜:=ℂ) iu.unit).contDiffAt
  rw [iu.unit_spec] at iv
  have f:ContDiffAt ℂ ω (fun z:ℂ=>z•kick p) l:=contDiffAt_id.smul contDiffAt_const
  exact (iv.comp l (kernel_smooth p l)).clm_apply f
theorem center (p:Params):slope p 0=0 ∧ profile p 0=uMap p ∧ source p 0=1:=by
  have z:(0:ℂ)•kick p=(0:S):=by ext x;change (0:ℂ)*_=0;ring
  have d:slope p 0=0:=by rw [slope,z,map_zero]
  have a:profile p 0=uMap p:=by simp [profile,d]
  exact ⟨d,a,by rw [source,a];simp [uMap,U,VectorShear.zero]⟩
theorem near_source (p:Params):Tendsto (slope p) (𝓝 0) (𝓝 0) ∧
    Tendsto (source p) (𝓝 0) (𝓝 1):=by
  have g:=good0 p
  have e:=((analytic_slope p g).continuousAt).tendsto
  rw [(center p).1] at e
  refine ⟨e,?_⟩
  have a:ContinuousAt (source p) 0:=by
    unfold source profile
    have v:ContinuousAt (fun z=>uMap p*(1+primitive (slope p z))) 0:=continuousAt_const.mul (continuousAt_const.add (primitive.continuous.continuousAt.comp (analytic_slope p g).continuousAt))
    exact (ContinuousMap.evalCLM ℂ VectorShear.zero).continuous.continuousAt.comp v
  simpa only [(center p).2.2] using a.tendsto
#print axioms fixed
#print axioms near_source
end AdS5CFT4.Gauge.RNVector.Hot
