import AdS5CFT4.Moduli.FullD3NullImpact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The genuine subcritical incoming radial quadrature reaches a
finite nonextremal horizon in finite affine parameter. Its advanced
coordinate derivative is regular there; the singular static time
does not cause a physical exterior turning barrier. This constructs
the monotone parameterization by r, with the usual inverse-component
geodesic interpretation; no high-frequency wave asymptotic asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Null
open Real Filter Set MeasureTheory
open scoped Topology Interval

def horizon(B:ℝ):ℝ:=sqrt (sqrt B)
theorem horizon_sq {B:ℝ}(Bp:0<B):(horizon B)^4=B:=by
  unfold horizon;rw [show ∀x:ℝ,x^4=(x^2)^2 by intro x;ring,sq_sqrt (sqrt_nonneg _),sq_sqrt Bp.le]
theorem horizon_pos {B:ℝ}(Bp:0<B):0<horizon B:=sqrt_pos.mpr (sqrt_pos.mpr Bp)

theorem exterior_of_horizon {B r:ℝ}(Bp:0<B)(H:horizon B<r):admissible B r:=by
  have hp:=horizon_pos Bp
  exact ⟨hp.trans H, by rw [←horizon_sq Bp];exact pow_lt_pow_left₀ H hp.le (by decide:4≠0)⟩

theorem horizon_potential_zero {B C:ℝ}(Bp:0<B)(Cp:0<C):potential B C (horizon B)=0:=by
  rw [potential_exact Cp (horizon_pos Bp)]
  unfold vX
  rw [show (horizon B^2)^2=horizon B^4 by ring,horizon_sq Bp,sub_self,zero_div]

def inSpeed(B C E b r:ℝ):ℝ:= -E*sqrt (allowed B C b r)
def affineDensity(B C E b r:ℝ):ℝ:=1/(E*sqrt (allowed B C b r))
def elapsed(B C E b r0 r:ℝ):ℝ:=∫s in r..r0,affineDensity B C E b s

theorem subcritical_positive_closed {B C b r:ℝ}(Bp:0<B)(Cp:0<C)(bp:0≤b)
    (H:b<bCrit B C)(rp:0<r):allowed B C b (critR B C)≤allowed B C b r ∧ 0<allowed B C b (critR B C):=by
  have Z:= (barrier_iff Bp.le Cp bp).2 H _ (critical_admissible Bp.le Cp).1
  have M:=mul_le_mul_of_nonneg_left (max_le Bp.le Cp rp) (sq_nonneg b)
  change b^2*potential B C r≤b^2*potential B C (critR B C) at M
  exact ⟨sub_le_sub_left M 1,Z⟩

theorem horizon_affine_bound {B C E b r0:ℝ}(Bp:0<B)(Cp:0<C)(Ep:0<E)(bp:0≤b)
    (H:b<bCrit B C)(r0p:horizon B<r0):
    0<elapsed B C E b r0 (horizon B) ∧
      elapsed B C E b r0 (horizon B)≤(r0-horizon B)/(E*sqrt (allowed B C b (critR B C))):=by
  let f:=affineDensity B C E b
  have hp:=horizon_pos Bp
  have A:IntervalIntegrable f volume (horizon B) r0:=by
    have M:Measurable f:=by unfold f affineDensity allowed potential F S FullBlackD3.H FullBlackD3.blackf;fun_prop
    let k:ℝ:=1/(E*sqrt (allowed B C b (critR B C)))
    have K:IntervalIntegrable (fun _ :ℝ=>k) volume (horizon B) r0:=intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le r0p.le]
    apply K.1.mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r R
    have Z:=subcritical_positive_closed Bp Cp bp H (hp.trans R.1)
    have E0:0<E*sqrt (allowed B C b r):=mul_pos Ep (sqrt_pos.mpr (Z.2.trans_le Z.1))
    have F0:0<E*sqrt (allowed B C b (critR B C)):=mul_pos Ep (sqrt_pos.mpr Z.2)
    change ‖1/(E*sqrt (allowed B C b r))‖≤k
    rw [Real.norm_eq_abs,abs_of_nonneg (one_div_pos.mpr E0).le]
    exact div_le_div_of_nonneg_left zero_le_one F0 (mul_le_mul_of_nonneg_left (sqrt_le_sqrt Z.1) Ep.le)
  have T:= (barrier_iff Bp.le Cp bp).2 H _ (critical_admissible Bp.le Cp).1
  change 0<(∫r in horizon B..r0,f r) ∧ _
  constructor
  · apply intervalIntegral.intervalIntegral_pos_of_pos_on A _ r0p
    intro r R
    have Z:=subcritical_positive_closed Bp Cp bp H (hp.trans R.1)
    exact one_div_pos.mpr (mul_pos Ep (sqrt_pos.mpr (Z.2.trans_le Z.1)))
  · have CI:IntervalIntegrable (fun _:ℝ=>1/(E*sqrt (allowed B C b (critR B C)))) volume (horizon B) r0:=intervalIntegrable_const
    have V:∀r∈Icc (horizon B) r0,f r≤1/(E*sqrt (allowed B C b (critR B C))):=by
      intro r R
      have Z:=subcritical_positive_closed Bp Cp bp H (hp.trans_le R.1)
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos Ep (sqrt_pos.mpr Z.2)) (mul_le_mul_of_nonneg_left (sqrt_le_sqrt Z.1) Ep.le)
    have K:=intervalIntegral.integral_mono_on r0p.le A CI V
    rw [intervalIntegral.integral_const,smul_eq_mul] at K
    simpa [elapsed,div_eq_mul_inv,f] using K

def advancedRate(B C E b r:ℝ):ℝ:=E*b^2/(S C r*(1+sqrt (allowed B C b r)))

theorem actual_advanced_rate {B C E b r:ℝ}(Cp:0<C)(hp:admissible B r)
    (Q:0≤allowed B C b r):
    E/F B C r+inSpeed B C E b r/F B C r=advancedRate B C E b r:=by
  unfold inSpeed advancedRate
  have Fp:=F_pos Cp hp
  have Sp:=S_pos Cp hp.1
  let z:=sqrt (allowed B C b r)
  have Z:z^2=1-b^2*(F B C r/S C r):=sq_sqrt Q
  have P:0<1+z:=by positivity
  change E/F B C r+ -E*z/F B C r=E*b^2/(S C r*(1+z))
  field_simp [Fp.ne',Sp.ne',P.ne']
  have K: S C r*z^2=S C r-b^2*F B C r:=by rw [Z];field_simp [Sp.ne'] <;>ring
  linear_combination -E*K

theorem finite_horizon_advanced {B C E b:ℝ}(Bp:0<B)(Cp:0<C):
    advancedRate B C E b (horizon B)=E*b^2/(2*S C (horizon B)):=by
  unfold advancedRate allowed
  rw [horizon_potential_zero Bp Cp]
  norm_num
  ring

#print axioms horizon_affine_bound
#print axioms actual_advanced_rate
#print axioms finite_horizon_advanced
end AdS5CFT4.Moduli.FullBlackD3.Null
