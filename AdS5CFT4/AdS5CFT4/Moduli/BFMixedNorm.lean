import AdS5CFT4.Moduli.BFMixedODE
import AdS5CFT4.Moduli.BFMixedLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Actual radial normalizability. The derivative of
W=z²(K₁²−K₀²) is −2zK₀², and the true logarithmic flux/log limits
at z=0 give W(0+)=1. Exponential large-z bounds give W(∞)=0.
The exact radial norm follows by improper FTC, including its convergence. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFMixed
open Real Filter Set MeasureTheory
open scoped Topology

theorem IR_exponential_bound(n:ℕ){p:ℝ}(hp:1≤p):
    0≤Kmoment n p∧Kmoment n p≤exp (-p/2)*Kmoment n (1/2):=by
  have pp:0<p:=zero_lt_one.trans_le hp
  unfold Kmoment
  refine ⟨integral_nonneg (moment_nonneg _ _),?_⟩
  rw [←integral_const_mul]
  apply setIntegral_mono_on (moment_integrable n pp) ((moment_integrable n (by norm_num)).const_mul _) measurableSet_Ioi
  intro t ht
  unfold moment
  have h: -p*cosh t≤-p/2-(1/2)*cosh t:=by nlinarith only [hp,one_le_cosh t,mul_nonneg (show 0≤p-1/2 by linarith) (sub_nonneg.mpr (one_le_cosh t))]
  calc _≤cosh t^n*exp (-p/2-(1/2)*cosh t):=mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity [cosh_pos t])
    _=_:=by rw [sub_eq_add_neg,exp_add];ring

theorem IR_weighted_moment(n:ℕ):Tendsto (fun p=>p*Kmoment n p) atTop (𝓝 0):=by
  have e:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)
  apply squeeze_zero' _ _ (show Tendsto (fun p:ℝ=>p*exp (-p/2)*Kmoment n (1/2)) atTop (𝓝 0) by
    have h:=e.mul_const (Kmoment n (1/2))
    rw [zero_mul] at h
    apply h.congr'
    exact Eventually.of_forall (fun p=>by
      change p^(1:ℝ)*exp (-(1/2:ℝ)*p)*Kmoment n (1/2)=p*exp (-p/2)*Kmoment n (1/2)
      rw [rpow_one,show -(1/2:ℝ)*p= -p/2 by ring]))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with p hp
    exact mul_nonneg (zero_le_one.trans hp) (IR_exponential_bound n hp).1
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with p hp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (IR_exponential_bound n hp).2 (zero_le_one.trans hp)

theorem UV_weighted_K0:Tendsto (fun p=>p*K0 p) (𝓝[>] 0) (𝓝 0):=by
  have e:Tendsto (fun p:ℝ=>p*log p) (𝓝[>] 0) (𝓝 0):=by
    simpa [rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one
  have d:=(show Tendsto (fun p:ℝ=>p) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul actual_log_constant_limit
  have h:=d.sub e
  simpa [mul_add,add_sub_cancel_right] using h

def wronskianWeight(z:ℝ):ℝ:=if z=0 then 1 else z^2*(Kmoment 1 z^2-K0 z^2)

theorem wronskian_jet {z:ℝ}(zp:0<z):
    HasDerivAt wronskianWeight (-2*z*K0 z^2) z:=by
  have ev:wronskianWeight=ᶠ[𝓝 z] (fun z=>z^2*(Kmoment 1 z^2-K0 z^2)):=by
    filter_upwards [eventually_gt_nhds zp] with p hp
    simp [wronskianWeight,hp.ne']
  have d:=((hasDerivAt_pow 2 z).mul (((measured_moment_derivative 1 zp).pow 2).sub ((K0_first zp).pow 2))).congr_of_eventuallyEq ev
  apply d.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,Pi.pow_apply]
  linear_combination 2*z*Kmoment 1 z*(actual_Bessel_relation zp)

theorem wronskian_UV:Tendsto wronskianWeight (𝓝[>] 0) (𝓝 1):=by
  have h:=(actual_flux_limit.pow 2).sub (UV_weighted_K0.pow 2)
  simp only [one_pow,zero_pow (by decide:2≠0),sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  unfold wronskianWeight
  rw [if_neg hz.ne']
  ring

theorem wronskian_IR:Tendsto wronskianWeight atTop (𝓝 0):=by
  have h:=((IR_weighted_moment 1).pow 2).sub ((IR_weighted_moment 0).pow 2)
  simp only [zero_pow (by decide:2≠0),sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  unfold wronskianWeight K0
  rw [if_neg hz.ne']
  ring

theorem wronskian_cont0:ContinuousWithinAt wronskianWeight (Ici 0) 0:=by
  have e:Ici (0:ℝ)=insert 0 (Ioi 0):=by
    ext z
    simp only [mem_Ici,mem_insert_iff,mem_Ioi]
    constructor
    · intro h;rcases eq_or_lt_of_le h with k|k
      · exact Or.inl k.symm
      · exact Or.inr k
    · rintro (h|h)
      · rw [h]
      · exact h.le
  rw [e,continuousWithinAt_insert_self]
  change Tendsto wronskianWeight (𝓝[>] 0) (𝓝 (wronskianWeight 0))
  simpa [wronskianWeight] using wronskian_UV

theorem actual_K0_norm:IntegrableOn (fun z=>z*K0 z^2) (Ioi (0:ℝ))∧
    (∫z in Ioi (0:ℝ),z*K0 z^2)=1/2:=by
  have hder:∀z∈Ioi (0:ℝ),HasDerivAt wronskianWeight (-2*z*K0 z^2) z:=fun z hz=>wronskian_jet hz
  have hn:∀z∈Ioi (0:ℝ),-2*z*K0 z^2≤0:=by intro z hz;exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz.out]) (sq_nonneg _)
  have i:=integrableOn_Ioi_deriv_of_nonpos wronskian_cont0 hder hn wronskian_IR
  have e:=integral_Ioi_of_hasDerivAt_of_nonpos wronskian_cont0 hder hn wronskian_IR
  have eq:(fun z:ℝ=> -2*z*K0 z^2) =fun z=> -2*(z*K0 z^2):=by funext z;ring
  rw [eq] at e i
  have int:IntegrableOn (fun z:ℝ=>z*K0 z^2) (Ioi 0):=by
    apply IntegrableOn.congr_fun (i.const_mul (-1/2:ℝ)) _ measurableSet_Ioi
    intro z _
    ring
  refine ⟨int,?_⟩
  rw [integral_const_mul] at e
  simp [wronskianWeight] at e
  linarith

theorem exact_scaled_K0_norm {p:ℝ}(pp:0<p):
    IntegrableOn (fun z=>z*K0 (p*z)^2) (Ioi (0:ℝ))∧(∫z in Ioi (0:ℝ),z*K0 (p*z)^2)=1/(2*p^2):=by
  let f:=fun z:ℝ=>z*K0 z^2
  have h:IntegrableOn (fun z=>f (p*z)) (Ioi (0:ℝ)):=by
    apply (integrableOn_Ioi_comp_mul_left_iff f 0 pp).mpr
    simpa [f] using actual_K0_norm.1
  have int:IntegrableOn (fun z=>z*K0 (p*z)^2) (Ioi (0:ℝ)):=by
    apply IntegrableOn.congr_fun (h.div_const p) _ measurableSet_Ioi
    intro z _
    unfold f
    field_simp [pp.ne']
  refine ⟨int,?_⟩
  have e:=integral_comp_mul_left_Ioi' f 0 pp
  simp only [mul_zero,smul_eq_mul] at e
  have eq:(fun z=>f (p*z))=fun z=>p*(z*K0 (p*z)^2):=by funext z;unfold f;ring
  rw [eq,integral_const_mul,show (∫z in Ioi (0:ℝ),f z)=1/2 from actual_K0_norm.2] at e
  apply (eq_div_iff (show 2*p^2≠0 by positivity)).mpr
  nlinarith only [e]
#print axioms actual_K0_norm
#print axioms exact_scaled_K0_norm
end AdS5CFT4.Moduli.BFMixed
