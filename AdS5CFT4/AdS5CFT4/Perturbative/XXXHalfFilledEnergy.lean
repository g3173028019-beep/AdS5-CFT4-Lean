import AdS5CFT4.Perturbative.XXXHalfFilledLieb
/-! # Actual half-filled one-loop energy density.
The physical root energy is 1/(u²+1/4), independently normalized by
the existing SU(2) one-loop spin-chain dictionary. Use genuine Cauchy
convolution at zero, its Fourier product, and an actual convergent
Fermi integral, obtaining 2 log 2 and hence g log 2/(4π²).
This is the unique continuum no-hole solution's energy; the discrete
finite-L Bethe empirical measure limit remains a separate input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.HalfFilled
open Real Complex Set MeasureTheory Filter
open scoped FourierTransform Topology
open AdS4CFT3.MellinContactDoubleFourier
set_option backward.isDefEq.respectTransparency false
def fermi (x:ℝ):ℝ:=1/(Real.exp (2*π*|x|)+1)
theorem product_fermi (ξ:ℝ):decay (1/2) ξ*rootDensity ξ=(fermi ξ:ℂ):=by
  have C:Real.cosh (π*ξ)=Real.cosh (π*|ξ|):=by rw [←Real.cosh_abs (π*ξ),abs_mul,abs_of_pos pi_pos]
  let t:=π*|ξ|
  have R:Real.exp (-t)*(1/(2*Real.cosh t))=1/(Real.exp (2*t)+1):=by
    have P:0<Real.exp t:=Real.exp_pos _
    have M:0<Real.exp t+(Real.exp t)⁻¹:=by positivity
    rw [Real.cosh_eq,show 2*t=t+t by ring,Real.exp_add,Real.exp_neg]
    field_simp [P.ne',M.ne',show Real.exp t*Real.exp t+1≠0 by positivity] <;>ring
  unfold decay rootDensity fermi
  rw [C,show -2*π*(1/2)*|ξ|= -t by unfold t;ring,show 2*π*|ξ|=2*t by unfold t;ring]
  exact_mod_cast R
theorem product_L1:Integrable (fun ξ:ℝ=>decay (1/2) ξ*rootDensity ξ):=by
  apply root_L1.norm.mono' ((decay_cont (1/2)).aestronglyMeasurable.mul root_cont.aestronglyMeasurable)
  apply ae_of_all;intro ξ
  change ‖decay (1/2) ξ*rootDensity ξ‖≤‖rootDensity ξ‖
  rw [norm_mul]
  have E:‖decay (1/2) ξ‖≤1:=by
    unfold decay;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.exp_le_one_iff]
    nlinarith [mul_nonneg pi_pos.le (abs_nonneg ξ)]
  exact (mul_le_mul_of_nonneg_right E (norm_nonneg _)).trans_eq (one_mul _)
theorem fermi_L1:Integrable fermi:=by
  have E:Integrable (fun ξ:ℝ=>(fermi ξ:ℂ)):=product_L1.congr (ae_of_all _ product_fermi)
  have F:=E.re
  change Integrable (fun x:ℝ=>(fermi x:ℂ).re) at F
  simpa only [Complex.ofReal_re] using F
def positiveFermi (x:ℝ):ℝ:=1/(Real.exp (2*π*x)+1)
def primitive (x:ℝ):ℝ:=Real.log (1+Real.exp (-2*π*x))
theorem primitive_der (x:ℝ):HasDerivAt primitive (-(2*π)*positiveFermi x) x:=by
  have D:=((hasDerivAt_id' x).const_mul (-2*π)).exp
  have G:HasDerivAt (fun x:ℝ=>1+Real.exp (-2*π*x)) (Real.exp (-2*π*x)*(-2*π)) x:=by simpa only [mul_one] using D.const_add 1
  have P:0<1+Real.exp (-2*π*x):=by positivity
  convert G.log P.ne' using 1
  · rfl
  · unfold positiveFermi
    rw [show -2*π*x= -(2*π*x) by ring,Real.exp_neg]
    field_simp [show Real.exp (2*π*x)≠0 from (exp_pos _).ne',show Real.exp (2*π*x)+1≠0 by positivity] <;>ring
theorem primitive_limit:Tendsto primitive atTop (𝓝 0):=by
  have T:Tendsto (fun x:ℝ=>-2*π*x) atTop atBot:=
    (tendsto_const_mul_atBot_of_neg (by linarith [pi_pos] : -2*π<0)).mpr tendsto_id
  have E:Tendsto (fun x:ℝ=>Real.exp (-2*π*x)) atTop (𝓝 0):=Real.tendsto_exp_atBot.comp T
  have S:Tendsto (fun x:ℝ=>1+Real.exp (-2*π*x)) atTop (𝓝 1):=by simpa using E.const_add 1
  change Tendsto (Real.log ∘ fun x:ℝ=>1+Real.exp (-2*π*x)) atTop (𝓝 0)
  simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp S
theorem positiveFermi_L1:IntegrableOn positiveFermi (Ioi (0:ℝ)):=by
  apply fermi_L1.integrableOn.congr_fun
  · intro x X
    unfold fermi positiveFermi;rw [abs_of_pos X]
  · exact measurableSet_Ioi
theorem half_fermi:(∫x in Ioi (0:ℝ),fermi x)=Real.log 2/(2*π):=by
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0)
    (fun x _=>primitive_der x) (positiveFermi_L1.const_mul (-(2*π))) primitive_limit
  rw [integral_const_mul] at E
  have J:(∫x in Ioi (0:ℝ),positiveFermi x)=∫x in Ioi (0:ℝ),fermi x:=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro x X;unfold positiveFermi fermi;rw [abs_of_pos X]
  rw [J] at E
  norm_num [primitive] at E
  apply (eq_div_iff (show 2*π≠0 by positivity)).mpr
  linarith
theorem full_fermi:(∫x:ℝ,fermi x)=Real.log 2/π:=by
  rw [←integral_add_compl measurableSet_Ioi fermi_L1,compl_Ioi]
  have E:(∫x in Iic (0:ℝ),fermi x)=∫x in Ioi (0:ℝ),fermi x:=by
    have T:=integral_comp_neg_Iic 0 fermi
    simpa [fermi] using T
  rw [E,half_fermi];ring
theorem physical_conv_zero:conv (1/2) rootDensity 0= ((Real.log 2/π:ℝ):ℂ):=by
  have E:𝓕 (conv (1/2) rootDensity)=(fun ξ=>decay (1/2) ξ*rootDensity ξ):=by
    funext ξ;rw [conv_transform (by norm_num) root_L1,root_fourier]
  have H:Integrable (𝓕 (conv (1/2) rootDensity)):=by rw [E];exact product_L1
  have B:=(conv_cont (by norm_num : (0:ℝ)<1/2) root_L1).fourierInv_fourier_eq (conv_L1 (by norm_num : (0:ℝ)<1/2) root_L1) H
  have A:=congrFun B 0
  rw [E,Real.fourierInv_eq_fourier_neg,neg_zero,formula] at A
  have T:(∫x:ℝ,phase x 0*(decay (1/2) x*rootDensity x))= ((Real.log 2/π:ℝ):ℂ):=by
    simp only [phase,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    simp_rw [product_fermi]
    rw [integral_complex_ofReal,full_fermi]
  exact A.symm.trans T
def rootEnergy:ℂ:=∫x:ℝ,rootDensity x/((x^2+1/4:ℝ):ℂ)
theorem actual_root_energy:rootEnergy= ((2*Real.log 2:ℝ):ℂ):=by
  unfold rootEnergy
  have E:(fun x:ℝ=>rootDensity x/((x^2+1/4:ℝ):ℂ))=fun x=>
    ((2*π:ℝ):ℂ)*(cauchy (1/2) x*rootDensity (0-x)):=by
    funext x
    rw [zero_sub,root_even]
    unfold cauchy
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (show x^2+1/4≠0 by positivity),
      Complex.ofReal_ne_zero.mpr pi_ne_zero] <;>ring
  rw [E,integral_const_mul,←conv_read,physical_conv_zero]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero] <;>ring
def anomalousPerSite (g:ℝ):ℝ:=g/(8*π^2)*rootEnergy.re
theorem actual_anomalousPerSite (g:ℝ):anomalousPerSite g=g*Real.log 2/(4*π^2):=by
  unfold anomalousPerSite
  rw [actual_root_energy,Complex.ofReal_re]
  ring
end AdS5CFT4.Perturbative.XXX.HalfFilled
#print axioms AdS5CFT4.Perturbative.XXX.HalfFilled.actual_anomalousPerSite
