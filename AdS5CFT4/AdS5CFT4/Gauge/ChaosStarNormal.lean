import AdS5CFT4.Gauge.ChaosStarMaster
import Mathlib.Analysis.Normed.Algebra.Exponential
/-! # A nonvanishing global normalizable solution at the chaos point
For Y=u²n the exact equation is (u³ n')'=−u² V n. A single bounded
Volterra fixed point on the *closed* radial interval enforces regularity
at u=0; the harmless overall scale is fixed at the horizon, n(1)=1.
The explicit uniform estimate rules out zeros, not just a formal series. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.VectorShear (left)
open scoped Topology Interval
def vR (u:ℝ):ℝ:=(2*u+1)/(2*(1+u)^2)
theorem vR_bounds {u:ℝ} (h:0≤u):0<vR u ∧ vR u≤1/2:=by
  have k:0<2*(1+u)^2:=by positivity
  refine ⟨div_pos (by linarith) k,(div_le_iff₀ k).2 ?_⟩;nlinarith [sq_nonneg u]
def pot:S:=⟨fun u=>(vR u:ℂ),by
  have a:Continuous (fun u:Seg=>(2:ℝ)*(u:ℝ)+1):=(continuous_const.mul continuous_subtypeVal).add continuous_const
  have b:Continuous (fun u:Seg=>(2:ℝ)*(1+(u:ℝ))^2):=continuous_const.mul ((continuous_const.add continuous_subtypeVal).pow 2)
  exact Complex.continuous_ofReal.comp (a.div b (fun u=>by have h:=u.property.1;dsimp;positivity))⟩
theorem pot_bound:‖pot‖≤1/2:=by
  apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ)≤1/2)).mpr;intro u
  simpa [pot,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (vR_bounds u.property.1).1] using (vR_bounds u.property.1).2
theorem left_bound (X:S):‖leftOp X‖≤ (1/3:ℝ)*‖X‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr;intro u
  let F:=fun t:ℝ=>((clip t:ℝ):ℂ)^2*X (left u (clip t))
  have e:∀ t∈Ioc (0:ℝ) 1,‖F t‖≤t^2*‖X‖:=by
    intro t ht;unfold F;rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have k:(clip t:ℝ)=t:=congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht))
    rw [k,abs_of_pos ht.1];gcongr;exact X.norm_coe_le_norm _
  have eq:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=F) zero_le_one (.of_forall e)
    ((show Continuous (fun t:ℝ=>t^2*‖X‖) by fun_prop).intervalIntegrable 0 1)
  change ‖∫ t in (0:ℝ)..1,F t‖≤_
  have d:=eq
  rw [intervalIntegral.integral_mul_const,integral_pow] at d;norm_num at d ⊢;exact d
theorem primitive_bound (X:S):‖primitive X‖≤‖X‖:=by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr;intro u;rw [primitive_exact,norm_neg]
  have p:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(u:ℝ)) (b:=1) (f:=extn X)
    (fun t _=>X.norm_coe_le_norm (clip t))
  rw [abs_of_nonneg (sub_nonneg.mpr u.property.2)] at p
  exact p.trans ((mul_le_mul_of_nonneg_left (by linarith [u.property.1]:1-(u:ℝ)≤1) (norm_nonneg _)).trans_eq (mul_one _))
def op:EndS:= -primitive.comp (leftOp.comp ((ContinuousLinearMap.mul ℂ S) pot))
theorem op_bound (X:S):‖op X‖≤(1/6:ℝ)*‖X‖:=by
  change ‖-primitive (leftOp (pot*X))‖≤_;rw [norm_neg]
  calc ‖primitive (leftOp (pot*X))‖≤‖leftOp (pot*X)‖:=primitive_bound _
       _≤(1/3:ℝ)*‖pot*X‖:=left_bound _
       _≤(1/3:ℝ)*((1/2:ℝ)*‖X‖):=by gcongr;exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right pot_bound (norm_nonneg _))
       _=_:=by ring
theorem good:‖op‖<1:=(op.opNorm_le_bound (by norm_num : (0:ℝ)≤1/6) op_bound).trans_lt (by norm_num)
def profile:S:=(Ring.inverse (1-op:EndS)) (1:S)
theorem fixed:profile-op profile=1:=by
  have h : ((1-op)*Ring.inverse (1-op):EndS)=1:=by rw [NormedRing.inverse_one_sub op good];exact (Units.oneSub op good).mul_inv
  exact congrArg (fun T:EndS=>T 1) h
theorem uniform:‖profile-1‖≤1/5:=by
  have eq:profile-1=op profile:=by rw [←fixed];abel
  have tri:=norm_add_le (profile-1) (1:S)
  rw [sub_add_cancel,norm_one] at tri
  rw [eq];have b:=op_bound profile;rw [eq] at tri;linarith
theorem lower (x:Seg):4/5≤(profile x).re:=by
  have e:=((profile-1).norm_coe_le_norm x).trans uniform
  have k:=Complex.abs_re_le_norm (profile x-1)
  change ‖profile x-1‖≤1/5 at e
  rw [Complex.sub_re,Complex.one_re] at k;linarith [neg_abs_le ((profile x).re-1)]
#print axioms uniform
end AdS5CFT4.Gauge.Chaos.Star
