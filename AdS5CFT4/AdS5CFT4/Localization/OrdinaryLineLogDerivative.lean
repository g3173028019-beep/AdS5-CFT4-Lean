import AdS5CFT4.Localization.OrdinaryLineLogCutoff
/-! Actual derivative of the finite-cutoff circular scalar
two-point power at Δ=1. Compact cutoff and positive chord
bound justify the parameter derivative inside the original
Lebesgue integral. No differentiation of the divergent
uncut integral. -/
noncomputable section
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryWeak

def logMajor(a:ℝ):ℝ:=|logChord a|+|log 2|+1
def dimKernel(γ y:ℝ):ℝ:=exp (-2*(1+γ)*logChord y)
def dimJet(γ y:ℝ):ℝ:=(-2*logChord y)*dimKernel γ y

theorem sin_arc_bound{a y:ℝ}(A:0<a)(B:a<π/2)(Y:y∈Icc a (π-a)):
    sin a ≤ sin y:=by
  by_cases H:y≤π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) H Y.1
  · rw [←sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith [Y.2])

theorem chord_major{a y:ℝ}(A:0<a)(B:a<π/2)(Y:y∈Icc a (π-a)):
    |logChord y|≤logMajor a:=by
  have C:0<sin a:=sin_pos_of_pos_of_lt_pi A (by linarith [pi_pos])
  have H:=sin_arc_bound A B Y
  have J:0<sin y:=lt_of_lt_of_le C H
  have K:logChord a≤logChord y:=by unfold logChord;exact Real.log_le_log (by positivity) (by linarith)
  have L:logChord y≤log 2:=by unfold logChord;exact Real.log_le_log (by positivity) (by linarith [sin_le_one y])
  rw [abs_le]
  unfold logMajor
  constructor
  · linarith [neg_abs_le (logChord a),abs_nonneg (log 2)]
  · linarith [le_abs_self (log 2),abs_nonneg (logChord a)]

theorem dim_deriv(γ y:ℝ):HasDerivAt (fun x=>dimKernel x y) (dimJet γ y) γ:=by
  have D:=((((hasDerivAt_id' γ).const_add 1).const_mul (-2)).mul_const (logChord y)).exp
  convert D using 1 <;> first | rfl | unfold dimJet dimKernel;ring

theorem dim_meas(γ:ℝ):Measurable (dimKernel γ):=by unfold dimKernel logChord;fun_prop
theorem jet_meas(γ:ℝ):Measurable (dimJet γ):=by unfold dimJet dimKernel logChord;fun_prop

theorem kernel_major{a γ y:ℝ}(A:0<a)(B:a<π/2)(Y:y∈Icc a (π-a))(G:γ∈Icc (-1:ℝ) 1):
    ‖dimKernel γ y‖≤exp (4*logMajor a) :=by
  have T:|1+γ|≤2:=by rw [abs_le];constructor <;>linarith [G.1,G.2]
  unfold dimKernel
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  calc _≤|(-2:ℝ)*(1+γ)*logChord y|:=le_abs_self _
       _=2*|1+γ| * |logChord y|:=by rw [abs_mul,abs_mul,abs_neg];norm_num
       _≤(2*2)*logMajor a:=
          mul_le_mul (mul_le_mul_of_nonneg_left T (by norm_num)) (chord_major A B Y) (abs_nonneg _) (by positivity)
       _=_:=by ring
  
theorem jet_major{a γ y:ℝ}(A:0<a)(B:a<π/2)(Y:y∈Icc a (π-a))(G:γ∈Icc (-1:ℝ) 1):
    ‖dimJet γ y‖≤2*logMajor a*exp (4*logMajor a):=by
  unfold dimJet
  rw [norm_mul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num:0<(2:ℝ))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (chord_major A B Y) (by norm_num)) (kernel_major A B Y G)
    (norm_nonneg _) (by unfold logMajor;positivity)

def dimIntegral(a γ:ℝ):ℝ:=4*π*(∫y in a..π-a,dimKernel γ y)

theorem dimIntegral_deriv{a:ℝ}(A:0<a)(B:a<π/2):
    HasDerivAt (dimIntegral a) (4*π*(∫y in a..π-a,dimJet 0 y)) 0:=by
  let μ:Measure ℝ:=volume.restrict (Ioc a (π-a))
  haveI:IsFiniteMeasure μ:=by
    unfold μ
    infer_instance
  have C:∀ᵐ y ∂μ,y∈Icc a (π-a):=by
    have H:∀ᵐ y ∂μ,y∈Ioc a (π-a):=ae_restrict_mem measurableSet_Ioc
    exact H.mono (fun y Y=>⟨Y.1.le,Y.2⟩)
  have N:Integrable (fun _ :ℝ=>2*logMajor a*exp (4*logMajor a)) μ:=integrable_const _
  have I:Integrable (dimKernel 0) μ:=by
    refine (integrable_const (exp (4*logMajor a))).mono' (dim_meas 0).aestronglyMeasurable ?_
    exact C.mono (fun y Y=>kernel_major A B Y (by norm_num))
  have D:= (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=dimKernel) (F':=dimJet) (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall (fun γ=>(dim_meas γ).aestronglyMeasurable))
    I (jet_meas 0).aestronglyMeasurable
    (C.mono (fun y Y γ G=>jet_major A B Y G))
    N (Eventually.of_forall (fun y γ _=>dim_deriv γ y))).2
  unfold dimIntegral
  simp_rw [intervalIntegral.integral_of_le (show a≤π-a by linarith)]
  exact D.const_mul (4*π)

theorem dimJet_zero{y:ℝ}(H:0<sin y):dimJet 0 y= -logDensity y/2:=by
  unfold dimJet dimKernel logDensity logChord cscSq
  simp only [add_zero,add_comm 1 0,mul_one]
  rw [show (-2:ℝ)*log (2*sin y)= -(log (2*sin y)+log (2*sin y)) by ring,
    exp_neg,exp_add,exp_log (by positivity)]
  field_simp [H.ne']
  <;>ring

theorem actual_log_is_derivative{a:ℝ}(A:0<a)(B:a<π/2):
    deriv (dimIntegral a) 0=logResponse a:=by
  rw [(dimIntegral_deriv A B).deriv]
  unfold logResponse
  have E:(∫y in a..π-a,dimJet 0 y)=∫y in a..π-a,-logDensity y/2:=by
    apply integral_congr
    intro y Y
    rw [uIcc_of_le (by linarith)] at Y
    exact dimJet_zero (sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le A Y.1) (by linarith [Y.2]))
  rw [E,intervalIntegral.integral_div,intervalIntegral.integral_neg]
  ring

theorem true_dimension_response:
    Tendsto (fun a=>deriv (dimIntegral a) 0-logCounterterm a) (𝓝[>]0) (𝓝 (2*π^2)):=by
  apply finite_log_response.congr'
  have A0:∀ᶠ a in 𝓝 (0:ℝ),a∈Iio (π/2):=Iio_mem_nhds (show (0:ℝ)<π/2 by linarith [pi_pos])
  have A:∀ᶠ a in 𝓝[>] (0:ℝ),a∈Iio (π/2):=A0.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,A] with a a0 a1
  rw [actual_log_is_derivative a0 a1]

#print axioms dimIntegral_deriv
#print axioms true_dimension_response
end AdS5CFT4.Localization.OrdinaryWeak
