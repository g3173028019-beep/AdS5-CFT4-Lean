import AdS5CFT4.Perturbative.FluxTubeScalarFourier
import AdS5CFT4.Perturbative.FluxTubeScalarDispersion
import AdS5CFT4.Perturbative.WheelRadialPeriod

/-! For the actual one-scalar rapidity weight and actual position-space
one-loop Hamiltonian, justify moving the Hamiltonian through the
rapidity integral. Independent measured Hφ and plane-wave γ therefore
give the same selected OPE coefficient with controlled integrability. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Filter Set

def integrand(σ t u:ℝ):ℂ:=bornWeight u*wave (2*u) σ*kernel (2*u) t
def thermalMajor(t:ℝ):ℝ:=BES.boseMoment 1 |t|
def rapidityMajor(u:ℝ):ℝ:=2*(1+|2*u|)*exp (-π*|u|)

theorem full_kernel_bound(p t:ℝ):
    ‖kernel p t‖≤2*(1+|p|)*thermalMajor t:=by
  rcases lt_trichotomy t 0 with T|E|T
  · rw [←neg_neg t,kernel_reflect,neg_neg]
    unfold thermalMajor;rw [abs_of_neg T]
    simpa only [abs_neg] using kernel_bound (-p) (neg_pos.mpr T)
  · subst t;simp [kernel,thermalMajor,BES.boseMoment]
  · unfold thermalMajor;rw [abs_of_pos T];exact kernel_bound p T

theorem thermalMajor_L1:Integrable thermalMajor:=by
  apply Integrable.of_integral_ne_zero
  unfold thermalMajor
  rw [integral_comp_abs,BES.bose_eval 1 (by norm_num)]
  positivity [BES.zetaPos (s:=2) (by norm_num)]

theorem thermalMajor_nonneg(t:ℝ):0≤thermalMajor t:=by
  unfold thermalMajor BES.boseMoment
  exact div_nonneg (pow_nonneg (abs_nonneg _) _) (sub_nonneg.mpr (one_le_exp_iff.mpr (abs_nonneg _)))

theorem rapidityMajor_L1:Integrable rapidityMajor:=by
  have A(n:ℕ):Integrable (fun u:ℝ=>Wheel.tailMoment π n |u|):=by
    apply Integrable.of_integral_ne_zero
    rw [integral_comp_abs,(Wheel.tail_value pi_pos n).2]
    positivity
  apply (((A 0).const_mul 2).add ((A 1).const_mul 4)).congr
  filter_upwards with u
  unfold rapidityMajor Wheel.tailMoment
  simp only [Pi.add_apply,pow_zero,pow_one,one_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,neg_mul]
  ring

theorem actual_product_L1(σ:ℝ):
    Integrable (fun x:ℝ×ℝ=>integrand σ x.1 x.2) (volume.prod volume):=by
  have A:=thermalMajor_L1.mul_prod rapidityMajor_L1
  have M:Measurable (fun x:ℝ×ℝ=>integrand σ x.1 x.2):=by
    unfold integrand bornWeight kernel wave;fun_prop
  apply A.mono' M.aestronglyMeasurable
  filter_upwards with x
  rcases x with ⟨t,u⟩
  unfold integrand
  rw [norm_mul,norm_mul,wave_norm,mul_one]
  calc
    _≤exp (-π*|u|)*(2*(1+|2*u|)*thermalMajor t):=
      mul_le_mul (bornWeight_norm u) (full_kernel_bound (2*u) t) (norm_nonneg _) (by positivity)
    _=_:=by unfold rapidityMajor;ring

theorem displacement_integral(σ t:ℝ):
    ((exp (-|t|):ℂ)*born σ-born (σ+t))/(sinh |t|:ℂ)=∫u:ℝ,integrand σ t u:=by
  unfold born
  rw [←integral_const_mul,←integral_sub ((born_wave_L1 σ).const_mul _) (born_wave_L1 (σ+t)),←integral_div]
  apply integral_congr_ae;filter_upwards with u
  unfold integrand
  rw [wave_add,kernel]
  ring

theorem fixed_rapidity_integral(σ u:ℝ):
    (∫t:ℝ,integrand σ t u)=bornWeight u*wave (2*u) σ*
      ((∫t in Ioi (0:ℝ),foldDensity (2*u) t):ℂ):=by
  unfold integrand
  rw [integral_const_mul,folded_integral]

theorem actual_OPE_Fubini(g σ:ℝ):
    H g born σ=∫u:ℝ,bornWeight u*wave (2*u) σ*(gamma g (2*u):ℂ):=by
  unfold H
  simp_rw [displacement_integral]
  rw [integral_integral_swap (actual_product_L1 σ),←integral_const_mul]
  apply integral_congr_ae;filter_upwards with u
  rw [fixed_rapidity_integral];unfold gamma
  push_cast
  rw [integral_complex_ofReal]
  ring

theorem actual_rapidity_OPE_coefficient(g σ:ℝ):
    (∫u:ℝ,bornWeight u*wave (2*u) σ*(-(gamma g (2*u):ℂ)))=
      (4*g^2*profile σ*log (2*cosh σ):ℝ):=by
  rw [show (fun u:ℝ=>bornWeight u*wave (2*u) σ*(-(gamma g (2*u):ℂ)))=
      (fun u=>-(bornWeight u*wave (2*u) σ*(gamma g (2*u):ℂ))) by funext u;ring,integral_neg,
      ←actual_OPE_Fubini]
  have E:born=fun σ=>(profile σ:ℂ):=funext actual_tree_measure
  rw [E,actual_scalar_profile]
  push_cast;ring

#print axioms actual_product_L1
#print axioms actual_rapidity_OPE_coefficient
end AdS5CFT4.Perturbative.FluxTube
