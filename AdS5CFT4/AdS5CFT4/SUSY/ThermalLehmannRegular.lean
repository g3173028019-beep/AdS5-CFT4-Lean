import AdS5CFT4.SUSY.ThermalLehmannStrip

/-! Actual midpoint-regularized thermal correlator.
The Lehmann weights are the genuine symmetric
e^{-β(E_m+E_n)/2}|O_mn|²/Z. They are nonnegative,
summable and symmetric under exchanging the two
states. This is the real-time strip midpoint used
for the subsequent long-time average. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology ComplexConjugate

def midWeight(d:Data)(p:Pair):ℝ:=weight d p*exp (-d.beta*gap d p/2)

lemma midWeight_actual(d:Data)(p:Pair):
    midWeight d p=exp (-d.beta*(d.energy p.1+d.energy p.2)/2)*strength d p/partition d:=by
  unfold midWeight weight gap
  rw [div_mul_eq_mul_div]
  congr 1
  rw [mul_assoc,mul_comm (strength d p),←mul_assoc,←exp_add]
  congr 1
  ring

lemma midWeight_nonneg(d:Data)(p:Pair):0≤midWeight d p:=mul_nonneg (weight_nonneg d p) (exp_pos _).le

lemma midWeight_swap(d:Data)(p:Pair):midWeight d p.swap=midWeight d p:=by
  rw [midWeight_actual,midWeight_actual,strength_swap]
  simp [add_comm]

lemma midpoint_strip(d:Data)(t:ℝ):closedStrip d ((t:ℂ)-Complex.I*(d.beta/2:ℝ)):=by
  unfold closedStrip
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,zero_mul,one_mul,add_zero,zero_add,zero_sub]
  constructor <;>linarith [d.beta_pos]

def oscillation(ω t:ℝ):ℂ:=Complex.exp (-Complex.I*(ω:ℂ)*(t:ℂ))

lemma oscillation_norm(ω t:ℝ):‖oscillation ω t‖=1:=by
  unfold oscillation
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]

def midCell(d:Data)(p:Pair)(t:ℝ):ℂ:=(midWeight d p:ℂ)*oscillation (gap d p) t

theorem actual_mid_cell(d:Data)(p:Pair)(t:ℝ):
    midCell d p t=cell d p ((t:ℂ)-Complex.I*(d.beta/2:ℝ)):=by
  unfold midCell midWeight oscillation cell phase
  push_cast
  have E: -Complex.I*((t:ℂ)-Complex.I*((d.beta:ℂ)/2))*(gap d p:ℂ)=
      -(d.beta:ℂ)*(gap d p:ℂ)/2+(-Complex.I*(gap d p:ℂ)*(t:ℂ)):=by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [E,Complex.exp_add]
  ring

lemma midCell_norm(d:Data)(p:Pair)(t:ℝ):‖midCell d p t‖=midWeight d p:=by
  rw [midCell,Complex.norm_mul,oscillation_norm,Complex.norm_real,Real.norm_of_nonneg (midWeight_nonneg d p),mul_one]

theorem actual_midWeight_summable(d:Data):Summable (midWeight d):=by
  have H:=actual_strip_absolute d _ (midpoint_strip d 0)
  have J(p:Pair):‖cell d p ((0:ℂ)-Complex.I*(d.beta/2:ℝ))‖=midWeight d p:=by
    rw [←show midCell d p 0=cell d p ((0:ℂ)-Complex.I*(d.beta/2:ℝ)) by simpa using actual_mid_cell d p 0,
      midCell_norm]
  change Summable (fun p=>‖cell d p ((0:ℂ)-Complex.I*(d.beta/2:ℝ))‖) at H
  simpa only [J] using H

def midCorrelator(d:Data)(t:ℝ):ℂ:=∑'p,midCell d p t

theorem actual_mid_correlator(d:Data)(t:ℝ):
    midCorrelator d t=correlator d ((t:ℂ)-Complex.I*(d.beta/2:ℝ)):=
  tsum_congr (fun p=>actual_mid_cell d p t)

#print axioms midWeight_actual
#print axioms actual_mid_cell
#print axioms actual_midWeight_summable
#print axioms actual_mid_correlator
end AdS5CFT4.SUSY.ThermalLehmann
