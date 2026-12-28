import AdS5CFT4.Gauge.R4CurrentLowPhase
/-! Actual UV first-frequency response and corrected fixed-temperature
normalization. For the reduced action, the higher-derivative/auxiliary
boundary contributions vanish in this dissipative UV coefficient
(the canonical prescription of arXiv:1804.01912 Eq.4.46, including
the H²/T² factor rather than the leading-only Eq.4.1).
We compute a coefficient in the joint first jets; neither expression
at finite γ nor the first-frequency truncation is an all-order solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Current
open Real
open AdS5CFT4.Gauge.R4Trailing

def lowProfile (γ w u:ℝ):ℂ:=
  1+Complex.I*(w:ℂ)*((phase0 u+γ*phase1 u:ℝ):ℂ)

theorem actual_unit_profile (γ w:ℝ):lowProfile γ w 0=1:=by
  unfold lowProfile
  rw [unit_source_and_uv_slope.1,unit_source_and_uv_slope.2.1]
  simp
theorem actual_uv_derivative (γ w:ℝ):
    HasDerivAt (lowProfile γ w) (Complex.I*(w:ℂ)*(1+(γ:ℂ)*1265/8)) 0:=by
  have P:HasDerivAt phase0 1 0:=by
    convert phase0_jet (u:=0) (by norm_num) using 1 <;>norm_num [f]
  have Q:HasDerivAt phase1 (1265/8) 0:=by
    convert (actual_phase1_jet 0).1 using 1 <;>norm_num [phase1D]
  have R:=((P.add (Q.const_mul γ)).ofReal_comp.const_mul (Complex.I*(w:ℂ))).const_add 1
  convert R using 1
  · rfl
  · push_cast;ring

theorem uv_im_ratio (γ w:ℝ):
    (deriv (lowProfile γ w) 0/lowProfile γ w 0).im=w*(1+γ*1265/8):=by
  rw [(actual_uv_derivative γ w).deriv,actual_unit_profile,div_one]
  simp [Complex.mul_im,Complex.mul_re,Complex.div_im,Complex.div_re]

/-- Canonical UV momentum coefficient for a unit boundary SO(2)
source, with g² the five-dimensional Maxwell coefficient. H²
arises from the original metric in u=(H/r)². -/
def uvScale (L H g2:ℝ):ℝ:=2*H^2/(L^3*g2)
def dcAtT (L T g2 γ:ℝ):ℝ:=
  uvScale L (horizonAtT L T γ) g2*
    (1+γ*deriv phase1 0)/(2*π*T)
def baseSigma (L T g2:ℝ):ℝ:=π*L*T/g2
theorem actual_kubo_readout {L T g2 w:ℝ}(hL:0<L)(hT:0<T)(hg:0<g2)(hw:w≠0)(γ:ℝ):
    uvScale L (horizonAtT L T γ) g2*
       (deriv (lowProfile γ w) 0/lowProfile γ w 0).im/(2*π*T*w)=dcAtT L T g2 γ:=by
  rw [uv_im_ratio,dcAtT,unit_source_and_uv_slope.2.2.2.2]
  field_simp [hT.ne',pi_ne_zero,hw] <;>ring

theorem actual_fixedT_ratio {L T g2:ℝ}(hL:0<L)(hT:0<T)(hg:0<g2)(γ:ℝ):
    dcAtT L T g2 γ=baseSigma L T g2*exp (-2*γ*tempCoeff)*(1+γ*1265/8):=by
  unfold dcAtT uvScale horizonAtT baseSigma
  rw [unit_source_and_uv_slope.2.2.2.2,mul_pow,mul_pow,mul_pow,pow_two (exp _),←exp_add]
  have E: -γ*tempCoeff+ -γ*tempCoeff= -2*γ*tempCoeff:=by ring
  rw [E]
  field_simp [hL.ne',hT.ne',hg.ne',pi_ne_zero] <;>ring

theorem true_conductivity_jet {L T g2:ℝ}(hL:0<L)(hT:0<T)(hg:0<g2):
    dcAtT L T g2 0=baseSigma L T g2 ∧
    HasDerivAt (dcAtT L T g2) (125*baseSigma L T g2) 0:=by
  constructor
  · rw [actual_fixedT_ratio hL hT hg];simp
  · have A:=(((hasDerivAt_id' (0:ℝ)).const_mul (-2)).mul_const tempCoeff).exp
    have B:HasDerivAt (fun t:ℝ=>1+t*1265/8) (1265/8) 0:=by
      convert ((hasDerivAt_const (0:ℝ) (1:ℝ)).add
        (((hasDerivAt_id' (0:ℝ)).mul_const 1265).div_const 8)) using 1 <;>ring
    have J:=(A.fun_mul B).const_mul (baseSigma L T g2)
    have E:(fun t=>baseSigma L T g2*exp (-2*t*tempCoeff)*(1+t*1265/8))=dcAtT L T g2:=
      funext fun t=>(actual_fixedT_ratio hL hT hg t).symm
    convert J using 1
    · rw [←E];funext t;ring
    · rw [temp_actual];simp;ring

/-- The absolute tree-level D3 coupling may be independently supplied
by the original KK/flux reduction; no exact finite-color assertion. -/
theorem D3_unit_charge_jet {L T g2:ℝ}(hL:0<L)(hT:0<T)(hg:0<g2)
    (N:ℕ)(kk:L/g2=(N:ℝ)^2/(8*π^2)):
    dcAtT L T g2 0=(N:ℝ)^2*T/(8*π) ∧
    HasDerivAt (dcAtT L T g2) (125*(N:ℝ)^2*T/(8*π)) 0:=by
  have E:baseSigma L T g2=(N:ℝ)^2*T/(8*π):=by
    unfold baseSigma
    calc
      π*L*T/g2=π*T*(L/g2):=by ring
      _=_:=by rw [kk];field_simp [pi_ne_zero]
  have J:=true_conductivity_jet hL hT hg
  rw [E] at J
  exact ⟨J.1,J.2.congr_deriv (by ring)⟩
#print axioms actual_uv_derivative
#print axioms actual_kubo_readout
#print axioms true_conductivity_jet
#print axioms D3_unit_charge_jet
end AdS5CFT4.Gauge.R4Current
