import AdS5CFT4.Moduli.D5GaugePhysicalBranch
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Actual thermal radial operator of the selected Killing
one-form worldvolume gauge mode. The coefficient 6/L² comes
from the independently derived fixed-charge quadratic form,
not a supplied vector harmonic dimension. Evaluate the genuine
operator on r^p; its asymptotic indicial equation has roots
p=2,-3 (standard normalizable AdS2 dimension Δ=3). No full
normal-mode spectrum or dynamical stability is claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal.GaugeMode
open Real Set Filter Black
open scoped Topology

def radialPowerFlux(L H p r:ℝ):ℝ:=lapse L H r*(p*r^(p-1))
def radialMass(L:ℝ):ℝ:=6/L^2

theorem actual_radial_power_flux{L r:ℝ}(Lp:0<L)(rp:0<r)(H p:ℝ):
    radialPowerFlux L H p r=p/L^2*(r^(p+1)-H^4*r^(p-3)):=by
  unfold radialPowerFlux lapse
  rw [show p+1=(p-1)+2 by ring,Real.rpow_add rp (p-1) 2,Real.rpow_two,
    show p-3=(p-1)-2 by ring,Real.rpow_sub rp (p-1) 2,Real.rpow_two]
  ring

theorem actual_radial_power_derivative{L r:ℝ}(Lp:0<L)(rp:0<r)(H p:ℝ):
    HasDerivAt (radialPowerFlux L H p)
      (p/L^2*((p+1)*r^p-H^4*(p-3)*r^(p-4))) r:=by
  have A:=Real.hasDerivAt_rpow_const (x:=r) (p:=p+1) (Or.inl rp.ne')
  have B:=Real.hasDerivAt_rpow_const (x:=r) (p:=p-3) (Or.inl rp.ne')
  have E:HasDerivAt (fun x:ℝ=>p/L^2*(x^(p+1)-H^4*x^(p-3)))
      (p/L^2*((p+1)*r^p-H^4*(p-3)*r^(p-4))) r:=by
    have J:=(A.sub (B.const_mul (H^4))).const_mul (p/L^2)
    convert J using 1 <;>simp only [show p+1-1=p by ring,show p-3-1=p-4 by ring] <;>ring
  apply E.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds rp] with r hr
  exact actual_radial_power_flux Lp hr H p

def normalizedRadial(L H p r:ℝ):ℝ:=
    (deriv (radialPowerFlux L H p) r-radialMass L*r^p)/r^p

theorem actual_indicial_residual{L r:ℝ}(Lp:0<L)(rp:0<r)(H p:ℝ):
    normalizedRadial L H p r=(p*(p+1)-6)/L^2-p*(p-3)*H^4/(L^2*r^4):=by
  unfold normalizedRadial radialMass
  rw [(actual_radial_power_derivative Lp rp H p).deriv,Real.rpow_sub rp,
    show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  field_simp [Lp.ne',rp.ne',Real.rpow_ne_zero (le_of_lt rp) rp.ne']
  ring

theorem actual_UV_indicial{L:ℝ}(Lp:0<L)(H p:ℝ):
    Tendsto (normalizedRadial L H p) atTop (𝓝 ((p*(p+1)-6)/L^2)):=by
  have Q:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4).const_mul (p*(p-3)*H^4/L^2)
  have R:=Q.const_sub ((p*(p+1)-6)/L^2)
  simp only [zero_pow (by decide:4≠0),mul_zero,sub_zero] at R
  apply R.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  rw [actual_indicial_residual Lp (zero_lt_one.trans hr)]
  field_simp [Lp.ne',show r≠0 from (zero_lt_one.trans hr).ne']

theorem actual_indicial_roots(p:ℝ):p*(p+1)-6=0↔p=2∨p= -3:=by
  have E:(p-2)*(p+3)=p*(p+1)-6:=by ring
  rw [←E,mul_eq_zero,sub_eq_zero]
  constructor <;>intro H
  · rcases H with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rcases H with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)

theorem actual_positive_delta(Δ:ℝ)(hp:0<Δ):(-Δ)*(-Δ+1)-6=0↔Δ=3:=by
  rw [actual_indicial_roots]
  constructor
  · rintro (H|H) <;>linarith
  · intro H;exact Or.inr (by linarith)

#print axioms actual_radial_power_derivative
#print axioms actual_indicial_residual
#print axioms actual_UV_indicial
#print axioms actual_positive_delta
end AdS5CFT4.Moduli.D5Thermal.GaugeMode
