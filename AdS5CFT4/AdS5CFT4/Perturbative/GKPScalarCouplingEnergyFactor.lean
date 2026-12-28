import AdS5CFT4.Perturbative.GKPScalarCouplingVacuumBound

/-! Literal J₀-subtracted physical absolute-energy kernel in the
Basso projection. Differentiate the actual ordinary Bessel mode,
with a global derivative bound not requiring an artificial rapidity
or spectral cutoff. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def energyFactor(g u t:ℝ):ℝ:=(bessel0 (g*t)*exp (-t/2)-cos (u*t))/t
def energyFactorJet(g t:ℝ):ℝ:= -2*bessel1 (g*t)*exp (-t/2)

theorem actual_energyFactor_jet(g u:ℝ){t:ℝ}(T:0<t):
    HasDerivAt (fun a=>energyFactor a u t) (energyFactorJet g t) g:=by
  have J:HasDerivAt bessel0 (-2*bessel1 (g*t)) (g*t):=by
    simpa only [mainMode,mainModeJet,Bool.false_eq_true,ite_false,allJ_one] using actual_mode_jet false (g*t)
  have A:HasDerivAt (fun a:ℝ=>a*t) t g:=by
    convert ((hasDerivAt_id' g).mul_const t) using 1 <;>ring
  have D:=(((J.comp g A).mul_const (exp (-t/2))).sub_const (cos (u*t))).div_const t
  unfold energyFactor energyFactorJet
  convert D using 1
  · funext a;rfl
  · change -2*bessel1 (g*t)*exp (-t/2)=(-2*bessel1 (g*t)*t*exp (-t/2))/t
    field_simp [T.ne']

theorem energyFactorJet_bound(g:ℝ){t:ℝ}(T:0<t):|energyFactorJet g t|≤2:=by
  unfold energyFactorJet
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2),abs_of_pos (exp_pos _)]
  calc
    _≤(2*1)*1:=mul_le_mul (mul_le_mul_of_nonneg_left (bessel1_bound _) (by norm_num))
      (exp_le_one_iff.mpr (by linarith)) (exp_pos _).le (by norm_num)
    _=_:=by ring

theorem energyFactor_slope_bound(g h u:ℝ){t:ℝ}(T:0<t)(H:h≠0):
    |h⁻¹*(energyFactor (g+h) u t-energyFactor g u t)|≤2:=by
  have D:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun a=>energyFactor a u t)
    (s:=univ) (fun a _=>(actual_energyFactor_jet a u T).differentiableAt)
    (fun a _=>by rw [(actual_energyFactor_jet a u T).deriv,Real.norm_eq_abs];exact energyFactorJet_bound a T)
    convex_univ (mem_univ g) (mem_univ (g+h))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left] at D
  rw [abs_mul,abs_inv]
  exact (mul_le_mul_of_nonneg_left D (by positivity)).trans_eq (by field_simp [abs_ne_zero.mpr H])

theorem energyFactor_meas(g u:ℝ):Measurable (energyFactor g u):=by
  unfold energyFactor
  exact (((continuous_bessel0.measurable.comp (by fun_prop:Measurable (fun t:ℝ=>g*t))).mul
    (by fun_prop:Measurable (fun t:ℝ=>exp (-t/2)))).sub (by fun_prop:Measurable (fun t:ℝ=>cos (u*t)))).div measurable_id

theorem energyFactorJet_meas(g:ℝ):Measurable (energyFactorJet g):=by
  unfold energyFactorJet
  exact (measurable_const.mul (continuous_bessel1.measurable.comp (by fun_prop:Measurable (fun t:ℝ=>g*t)))).mul
    (by fun_prop:Measurable (fun t:ℝ=>exp (-t/2)))

#print axioms actual_energyFactor_jet
#print axioms energyFactor_slope_bound
end AdS5CFT4.Perturbative.BES.Cusp
