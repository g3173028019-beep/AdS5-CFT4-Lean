import AdS5CFT4.Perturbative.FluxTubeScalarProfile
import AdS5CFT4.Perturbative.XXXHalfFilledSech

/-! The independent actual BSV rapidity measure at tree level,
µ(u)=g²π/cosh(πu), with the physical 1/g² charged-pentagon
normalization and du/(2π), and leading momentum p=2u.
Its literal integral is evaluated by the previously proved complex
Euler beta/Gamma Fourier identity, not by postulating the coordinate
profile. BSV arXiv:1306.2058, (58),(86),(87). -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Filter Set
open scoped FourierTransform
open AdS4CFT3.MellinContactDoubleFourier

def bornWeight(u:ℝ):ℂ:=((1/(2*cosh (π*u)):ℝ):ℂ)
def born(σ:ℝ):ℂ:=∫u:ℝ,bornWeight u*wave (2*u) σ

theorem wave_norm(p σ:ℝ):‖wave p σ‖=1:=by
  unfold wave;rw [Complex.norm_exp];simp [Complex.mul_re]

theorem bornWeight_L1:Integrable bornWeight:=XXX.HalfFilled.root_L1

theorem bornWeight_norm(u:ℝ):‖bornWeight u‖≤exp (-π*|u|):=by
  have E:cosh (π*u)=cosh (π*|u|):=by
    rcases le_or_gt 0 u with U|U
    · rw [abs_of_nonneg U]
    · rw [abs_of_neg U,mul_neg,cosh_neg]
  unfold bornWeight
  rw [E,Complex.norm_real,Real.norm_of_nonneg (by positivity),cosh_eq,show -π*|u|=-(π*|u|) by ring,exp_neg]
  have P:0<exp (π*|u|):=exp_pos _
  have N:0<exp (-(π*|u|)):=exp_pos _
  rw [←one_div]
  apply div_le_div_of_nonneg_left (by norm_num) P
  linarith [one_div_pos.mpr P]

theorem actual_tree_measure(σ:ℝ):born σ=(profile σ:ℂ):=by
  have E:=XXX.HalfFilled.root_fourier (-σ/π)
  rw [formula] at E
  have F (u:ℝ):phase u (-σ/π)=wave (2*u) σ:=by
    unfold phase wave
    congr 1
    push_cast;field_simp [pi_ne_zero] <;>ring
  simp_rw [F] at E
  unfold born
  simp_rw [bornWeight, mul_comm ((1/(2*cosh (π*_)):ℝ):ℂ)]
  change (∫u:ℝ,wave (2*u) σ*XXX.HalfFilled.rootDensity u)=_
  rw [E];unfold XXX.HalfFilled.rootDensity profile
  rw [show π*(-σ/π)=-σ by field_simp,cosh_neg]

theorem born_wave_L1(σ:ℝ):Integrable (fun u:ℝ=>bornWeight u*wave (2*u) σ):=by
  apply bornWeight_L1.norm.mono' (by unfold bornWeight wave;fun_prop)
  filter_upwards with u
  rw [norm_mul,wave_norm,mul_one]

#print axioms actual_tree_measure
end AdS5CFT4.Perturbative.FluxTube
