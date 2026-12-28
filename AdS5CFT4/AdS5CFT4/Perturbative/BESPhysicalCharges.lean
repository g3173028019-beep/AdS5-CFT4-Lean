import AdS5CFT4.Perturbative.BESDressingWeak
import AdS5CFT4.Perturbative.MagnonCentralCharacter
/-! # First selected physical-momentum dressing contribution.
Use the inverse Zhukovsky variables of the existing positive
centrally extended magnon representation, and the actual q₂,q₃
charge differences (not just a postulated trigonometric leading term).
The independently integrated c₂₃ coefficient gives the familiar
Konishi asymptotic p=±2π/3 contribution. The infinite other-charge
sum and finite-volume corrections are explicitly not included. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex Filter MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def ρ (g p:ℝ):ℝ:=4*Real.sin (p/2)/(1+energy g p)
def invPlus (g p:ℝ):ℂ:=((g*ρ g p:ℝ):ℂ)*phase (-(p/2))
def invMinus (g p:ℝ):ℂ:=((g*ρ g p:ℝ):ℂ)*phase (p/2)
def q2 (g p:ℝ):ℂ:=I*(invPlus g p-invMinus g p)
def q3 (g p:ℝ):ℂ:=(I/2)*((invPlus g p)^2-(invMinus g p)^2)
def q2Scaled (g p:ℝ):ℝ:=2*ρ g p*Real.sin (p/2)
def q3Scaled (g p:ℝ):ℝ:=(ρ g p)^2*Real.sin p
theorem phase_sine (p:ℝ):I*(phase (-p)-phase p)=((2*Real.sin p:ℝ):ℂ):=by
  simp only [phase,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.ofReal_mul]
  push_cast
  ring_nf;simp [Complex.I_sq] <;>ring
theorem q2_actual (g p:ℝ):q2 g p=((g*q2Scaled g p:ℝ):ℂ):=by
  calc q2 g p=((g*ρ g p:ℝ):ℂ)*(I*(phase (-(p/2))-phase (p/2))):=by unfold q2 invPlus invMinus;ring
       _=_:=by rw [phase_sine];unfold q2Scaled;push_cast;ring
theorem q3_actual (g p:ℝ):q3 g p=((g^2*q3Scaled g p:ℝ):ℂ):=by
  unfold q3 invPlus invMinus
  rw [mul_pow,mul_pow,show phase (-(p/2))^2=phase (-p) by rw [show -(p/2)=(-p)/2 by ring,marker],marker]
  calc _=(((g*ρ g p:ℝ):ℂ)^2/2)*(I*(phase (-p)-phase p)):=by ring
       _=_:=by rw [phase_sine];unfold q3Scaled;push_cast;ring
theorem continuous_rho (p:ℝ):Continuous (fun g=>ρ g p):=by
  have C:Continuous (fun g=>energy g p):=by unfold energy;fun_prop
  exact continuous_const.div (continuous_const.add C) (fun g=>by change 1+energy g p≠0;exact (show 0<1+energy g p by linarith [energy_pos g p]).ne')
theorem continuous_q2scaled (p:ℝ):Continuous (fun g=>q2Scaled g p):=(continuous_const.mul (continuous_rho p)).mul continuous_const
theorem continuous_q3scaled (p:ℝ):Continuous (fun g=>q3Scaled g p):=((continuous_rho p).pow 2).mul continuous_const
theorem q2_zero (p:ℝ):q2Scaled 0 p=4*Real.sin (p/2)^2:=by unfold q2Scaled ρ energy;norm_num;ring
theorem q3_zero (p:ℝ):q3Scaled 0 p=4*Real.sin (p/2)^2*Real.sin p:=by unfold q3Scaled ρ energy;norm_num <;>try ring <;>simp
theorem dressing_boundary : Tendsto scaledC23 (𝓝 (0:ℝ)) (𝓝 (4*zeta 3)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun g=>norm_nonneg _) (g:=fun g:ℝ=>3360*g^4*zeta 7+40*g^2*zeta 5)
  · intro g;rw [Real.norm_eq_abs]
    calc _=|(scaledC23 g-(4*zeta 3-40*g^2*zeta 5)) + (-40*g^2*zeta 5)|:=by congr 1;ring
         _≤|scaledC23 g-(4*zeta 3-40*g^2*zeta 5)|+|-40*g^2*zeta 5|:=abs_add_le ..
         _≤3360*g^4*zeta 7+40*g^2*zeta 5:=by
           have N:-40*g^2*zeta 5≤0:=by nlinarith [mul_nonneg (sq_nonneg g) (zetaPos (s:=5) (by decide)).le]
           have E:|-40*g^2*zeta 5|=40*g^2*zeta 5:=by rw [abs_of_nonpos N];ring
           rw [E];exact add_le_add (controlled_scaled_dressing g) le_rfl
  · have C:Continuous (fun g:ℝ=>3360*g^4*zeta 7+40*g^2*zeta 5):=by fun_prop
    have E:Tendsto (fun g:ℝ=>3360*g^4*zeta 7+40*g^2*zeta 5) (𝓝 (0:ℝ)) (𝓝 (3360*(0:ℝ)^4*zeta 7+40*(0:ℝ)^2*zeta 5)):=C.continuousAt.tendsto
    simpa using E
def theta23 (g p q:ℝ):ℝ:=actualC23 g*((q2 g p).re*(q3 g q).re-(q2 g q).re*(q3 g p).re)
def scaledTheta (g p q:ℝ):ℝ:=scaledC23 g*(q2Scaled g p*q3Scaled g q-q2Scaled g q*q3Scaled g p)
theorem actual_theta_scaling (g p q:ℝ):theta23 g p q=g^6*scaledTheta g p q:=by
  unfold theta23 scaledTheta;rw [q2_actual,q2_actual,q3_actual,q3_actual,integral_scaling]
  simp only [Complex.ofReal_re];ring
theorem leading_theta (p q:ℝ):
    Tendsto (fun g:ℝ=>theta23 g p q/g^6) (𝓝[≠] 0)
      (𝓝 (4*zeta 3*(4*Real.sin (p/2)^2*(4*Real.sin (q/2)^2*Real.sin q)-
                    4*Real.sin (q/2)^2*(4*Real.sin (p/2)^2*Real.sin p)))):=by
  have H:Continuous (fun g:ℝ=>q2Scaled g p*q3Scaled g q-q2Scaled g q*q3Scaled g p):=
    ((continuous_q2scaled p).mul (continuous_q3scaled q)).sub ((continuous_q2scaled q).mul (continuous_q3scaled p))
  have L:Tendsto (fun g:ℝ=>scaledTheta g p q) (𝓝[≠] (0:ℝ))
      (𝓝 (4*zeta 3*(q2Scaled 0 p*q3Scaled 0 q-q2Scaled 0 q*q3Scaled 0 p))):=
    (dressing_boundary.mul H.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  simp only [q2_zero,q3_zero] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:={0}ᶜ)] with g G
  exact (show scaledTheta g p q=theta23 g p q/g^6 by rw [actual_theta_scaling,mul_div_cancel_left₀ _ (pow_ne_zero _ (show g≠0 from G))])
theorem konishi_lead:
    Tendsto (fun g:ℝ=>theta23 g (2*π/3) (-(2*π/3))/g^6) (𝓝[≠] 0)
      (𝓝 (-36*Real.sqrt 3*zeta 3)):=by
  convert leading_theta (2*π/3) (-(2*π/3)) using 2
  have A:(2*π/3)/2=π/3:=by ring
  rw [A,show -(2*π/3)/2= -(π/3) by ring]
  have B:Real.sin (2*π/3)=Real.sqrt 3/2:=by rw [show 2*π/3=π-π/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]
  simp only [Real.sin_neg,neg_sq,Real.sq_sin_pi_div_three,B]
  ring
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.q2_actual
#print axioms AdS5CFT4.Perturbative.BES.q3_actual
#print axioms AdS5CFT4.Perturbative.BES.konishi_lead
