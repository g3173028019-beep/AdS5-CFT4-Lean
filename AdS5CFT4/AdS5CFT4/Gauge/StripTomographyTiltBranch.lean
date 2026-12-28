import AdS5CFT4.Gauge.StripTomographyTiltMetric
/-! Fix turning depth Z. The cyclic momentum P(E) is even,
so its first variation vanishes. Positivity of F and Lipschitz
reciprocal lapse give an actual uniform real spacelike branch for
small E, including arbitrary proximity to the turning singularity.
The global boundary extremal family is a separate physical input. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real Filter Set
open scoped Topology

def turnP(F:ℝ→ℝ)(Z e:ℝ):ℝ:=sqrt (1/Z^6+e^2/F Z)
def turnD0(Z z:ℝ):ℝ:=1-z^6/Z^6
def turnD(F:ℝ→ℝ)(Z e z:ℝ):ℝ:=turnD0 Z z+e^2*z^6*(1/F z-1/F Z)
def tiltKernel(H F:ℝ→ℝ)(Z e z:ℝ):ℝ:=H z*z^3/(F z*sqrt (turnD F Z e z))

theorem turn_momentum_sq {F:ℝ→ℝ}{Z:ℝ}(Zp:0<Z)(fp:0<F Z)(e:ℝ):
    (turnP F Z e)^2=1/Z^6+e^2/F Z:=sq_sqrt (by positivity)

theorem turn_branch_denom {F:ℝ→ℝ}{Z z:ℝ}(Zp:0<Z)(fp:0<F Z)(e:ℝ):
    tiltD z (F z) (turnP F Z e) e=turnD F Z e z:=by
  unfold tiltD turnD turnD0
  rw [turn_momentum_sq Zp fp]
  ring

theorem turn_position {F:ℝ→ℝ}{Z:ℝ}(Zp:0<Z)(e:ℝ):turnD F Z e Z=0:=by
  unfold turnD turnD0
  simp [Zp.ne']

theorem turn_even_stationary {F:ℝ→ℝ}{Z:ℝ}(Zp:0<Z)(fp:0<F Z):
    HasDerivAt (turnP F Z) 0 0:=by
  have D:HasDerivAt (fun e:ℝ=>1/Z^6+e^2/F Z) 0 0:=by
    convert ((((hasDerivAt_id' (0:ℝ)).fun_pow 2).div_const (F Z)).const_add (1/Z^6)) using 1 <;> ring
  have P:=D.sqrt (by simp;positivity)
  unfold turnP
  simpa [one_div] using P

theorem turn_d0_lower {Z z:ℝ}(zp:0≤z)(hz:z≤Z)(Zp:0<Z):
    (Z-z)/Z≤turnD0 Z z:=by
  have R:0≤z/Z:=by positivity
  have U:z/Z≤1:=(div_le_one Zp).mpr hz
  have S:(z/Z)^6≤(z/Z)^1:=by
    have V:(z/Z)^5≤1:=pow_le_one₀ R U
    rw [show (6:ℕ)=1+5 by norm_num,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg R _) V
  rw [div_pow,pow_one] at S
  unfold turnD0
  rw [sub_div,div_self Zp.ne']
  linarith

theorem turn_uniform_bound {F:ℝ→ℝ}{Z z e M:ℝ}(Zp:0<Z)(hz:z∈Ioo 0 Z)
    (Mp:0≤M)(recip:|1/F z-1/F Z|≤M*(Z-z))
    (small:e^2*Z^7*M≤1/2):
    turnD0 Z z/2≤turnD F Z e z:=by
  have low:=turn_d0_lower hz.1.le hz.2.le Zp
  have diff:0≤Z-z:=sub_nonneg.mpr hz.2.le
  have D:0≤turnD0 Z z:=(div_nonneg diff Zp.le).trans low
  have A:|e^2*z^6*(1/F z-1/F Z)|≤e^2*Z^7*M*turnD0 Z z:=by
    rw [abs_mul,abs_of_nonneg (by positivity:e^2*z^6≥0)]
    calc
      _≤e^2*z^6*(M*(Z-z)):=mul_le_mul_of_nonneg_left recip (by positivity)
      _≤e^2*Z^6*(M*(Z-z)):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2.le _) (sq_nonneg _)) (by positivity)
      _=e^2*Z^7*M*((Z-z)/Z):=by field_simp [Zp.ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_left low (by positivity)
  have B:=mul_le_mul_of_nonneg_right small D
  have C:=neg_abs_le (e^2*z^6*(1/F z-1/F Z))
  unfold turnD
  linarith

theorem turn_d0_positive {Z z:ℝ}(hz:z∈Ioo 0 Z)(Zp:0<Z):0<turnD0 Z z:=
  (div_pos (sub_pos.mpr hz.2) Zp).trans_le (turn_d0_lower hz.1.le hz.2.le Zp)

theorem tilt_kernel_bound {H F:ℝ→ℝ}{Z z e M:ℝ}(Zp:0<Z)(hz:z∈Ioo 0 Z)
    (hp:0≤H z)(fp:0<F z)(Mp:0≤M)
    (recip:|1/F z-1/F Z|≤M*(Z-z))
    (small:e^2*Z^7*M≤1/2):
    0≤tiltKernel H F Z e z ∧
    tiltKernel H F Z e z≤sqrt 2*tiltKernel H F Z 0 z:=by
  have D0:=turn_d0_positive hz Zp
  have D:=turn_uniform_bound Zp hz Mp recip small
  have E:0<turnD F Z e z:=(half_pos D0).trans_le D
  have S:=sqrt_le_sqrt D
  rw [sqrt_div D0.le] at S
  have R:0<sqrt 2:=by positivity
  have SS:sqrt (turnD0 Z z)≤sqrt 2*sqrt (turnD F Z e z):=by
    have J:=(div_le_iff₀ R).mp S
    linarith
  have ez:turnD F Z 0 z=turnD0 Z z:=by simp [turnD]
  unfold tiltKernel
  rw [ez]
  refine ⟨div_nonneg (mul_nonneg hp (pow_nonneg hz.1.le _)) (mul_nonneg fp.le (sqrt_nonneg _)),?_⟩
  have P:0<F z*sqrt (turnD F Z e z):=by positivity
  have Q:0<F z*sqrt (turnD0 Z z):=by positivity
  apply (div_le_iff₀ P).mpr
  rw [show sqrt 2*(H z*z^3/(F z*sqrt (turnD0 Z z)))*(F z*sqrt (turnD F Z e z)) =
      (H z*z^3)*(sqrt 2*sqrt (turnD F Z e z)/sqrt (turnD0 Z z)) by
    field_simp [fp.ne',(sqrt_pos.mpr D0).ne'] <;> ring]
  exact le_mul_of_one_le_right (mul_nonneg hp (pow_nonneg hz.1.le _))
    ((one_le_div (sqrt_pos.mpr D0)).mpr SS)

#print axioms turn_branch_denom
#print axioms turn_even_stationary
#print axioms turn_uniform_bound
#print axioms tilt_kernel_bound
end AdS5CFT4.Gauge.StripTomography
