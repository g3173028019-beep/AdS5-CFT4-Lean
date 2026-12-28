import AdS5CFT4.Localization.InstantonRectangleResidue
import AdS5CFT4.Localization.InstantonResolventJets
/-! # Conditional SU(2) divisor-pair measured mass and coupling response
The exact original rectangle residue readout is inserted under
the literal rank-two squared-Vandermonde Gaussian measure.
The real eigenvalue collision carries zero weight. Both actual
Y derivatives pass through the original integral with bounded
resolvents. This is a conditional rectangle-sector endpoint,
not a proof of the missing all-Young classification.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.InstantonRectangle
open InstantonResolvent
def couplingGap(Y:ℝ)(x:cartan 2):ℝ:=(x 0-x 1)/(2*sqrt Y)
def S(p q:ℝ):ℝ:=p+q
def K(p q:ℝ):ℝ:=p*q
def C0(p q:ℝ):ℝ:= -2*(p+q)/(p*q)
def C1(p q:ℝ):ℝ:=2/(p+q)
def C2(p q:ℝ):ℝ:= -4*(p-q)^2/(p+q)^3
def beta(p q:ℝ)(x:cartan 2):ℝ:=(x 0-x 1)^2/(4*(p+q)^2)
theorem beta_measurable(p q:ℝ):Measurable (beta p q):=by unfold beta;fun_prop
theorem beta_nonneg(p q:ℝ)(x:cartan 2):0 ≤ beta p q x:=by unfold beta;positivity
theorem beta_integrable(p q:ℝ):Integrable (beta p q) (weylMeasure 2):=
  (MassPairs.int_gap (N:=2) 0 1 2).div_const (4*(p+q)^2)
theorem beta_sq_integrable(p q:ℝ):Integrable (fun x↦(beta p q x)^2) (weylMeasure 2):=by
  convert (MassPairs.int_gap (N:=2) 0 1 4).div_const ((4*(p+q)^2)^2) using 1
  funext x;unfold beta;rw [div_pow];ring
instance rank2_finite : IsFiniteMeasure (weylMeasure 2):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero: (1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos 2).ne'

theorem weighted_regular(p q:ℝ)(P:0 < p)(Q:0 < q)(Y:ℝ)(Y0:0 < Y)(x:cartan 2):
    (weylWeight x:ℂ)*(residueReadout p q (couplingGap Y x)+
      residueReadout p q (-(couplingGap Y x:ℂ)))=
      (weylWeight x:ℂ)*(regular p q (couplingGap Y x):ℂ):=by
  by_cases H:couplingGap Y x=0
  · have E:x 0=x 1:=by
      unfold couplingGap at H
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp H).resolve_right (by positivity))
    have W:weylWeight x=0:=by
      unfold weylWeight
      have V : (Matrix.vandermonde x).det=0:=by
        apply Matrix.det_zero_of_row_eq (by decide:(0:Fin 2)≠1)
        funext j
        simp [Matrix.vandermonde,E]
      rw [V,zero_pow (by decide)]
    simp [W]
  · rw [two_upper_residues p q _ P Q H]

theorem one_rectangle_hessian(d:ℝ):regular 1 1 d= -4+4/(d^2+4):=by
  norm_num [regular]

theorem regular_resolvent(p q:ℝ)(P:0 < p)(Q:0 < q)(Y:ℝ)(Y0:0 < Y)(x:cartan 2):
    regular p q (couplingGap Y x)=C0 p q+F (C1 p q) (C2 p q) Y (beta p q x):=by
  have U:0 < p+q:=add_pos P Q
  have A:0 < Y+beta p q x:=add_pos_of_pos_of_nonneg Y0 (beta_nonneg _ _ _)
  have B:0 < (couplingGap Y x)^2+(p+q)^2:=by positivity
  unfold regular C0 C1 C2 F r beta couplingGap at *
  rw [div_pow,mul_pow,sq_sqrt Y0.le]
  field_simp [P.ne',Q.ne',U.ne',Y0.ne',A.ne']
  ring

def measured(p q y:ℝ):ℝ:=C0 p q+avg (weylMeasure 2) (beta p q) (C1 p q) (C2 p q) y/partition 2
def measured1(p q y:ℝ):ℝ:=avg1 (weylMeasure 2) (beta p q) (C1 p q) (C2 p q) y/partition 2
def measured2(p q y:ℝ):ℝ:=avg2 (weylMeasure 2) (beta p q) (C1 p q) (C2 p q) y/partition 2

theorem actual_measured(p q:ℝ)(P:0 < p)(Q:0 < q){y:ℝ}(Y:0 < y):
    measured p q y=(∫x:cartan 2,regular p q (couplingGap y x) ∂weylMeasure 2)/partition 2:=by
  have I:=F_int (weylMeasure 2) (beta p q) (beta_measurable p q) (beta_nonneg p q) (C1 p q) (C2 p q) Y
  simp_rw [regular_resolvent p q P Q y Y,measured,avg]
  rw [integral_add (integrable_const _) I]
  have E:(∫_:cartan 2,C0 p q ∂weylMeasure 2)=C0 p q*partition 2:=by
    calc
      _=∫_:cartan 2,C0 p q*1 ∂weylMeasure 2:=by simp
      _=_:=by rw [integral_const_mul,MassLinear.measure_one]
  rw [E]
  field_simp [(partition_pos 2).ne']

theorem measured_d0(p q:ℝ){y:ℝ}(Y:0 < y):
    HasDerivAt (measured p q) (measured1 p q y) y:=by
  have D:=avg_deriv (weylMeasure 2) (beta p q) (beta_measurable p q) (beta_nonneg p q)
    (beta_integrable p q) (C1 p q) (C2 p q) Y
  exact (D.div_const _).const_add (C0 p q)
theorem measured_d1(p q:ℝ){y:ℝ}(Y:0 < y):
    HasDerivAt (measured1 p q) (measured2 p q y) y:=by
  have D:=avg1_deriv (weylMeasure 2) (beta p q) (beta_measurable p q) (beta_nonneg p q)
    (beta_integrable p q) (beta_sq_integrable p q) (C1 p q) (C2 p q) Y
  exact D.div_const _

def amplitude(p q y:ℝ):ℝ:=y^2/4*(measured2 p q y-4*K p q*measured1 p q y)
def mode(p q y θ:ℝ):ℝ:=exp (-2*K p q*y)*cos (K p q*θ)*measured p q y

/-- Physical coordinates y=πτ₂ and θ=2πτ₁, hence Δτ/4
=y²(∂y²+4∂θ²)/4. The literal angular derivative cancels k². -/
theorem actual_fourier_laplacian(p q:ℝ){y:ℝ}(Y:0 < y)(θ:ℝ):
    y^2/4*(deriv (deriv (fun t↦mode p q t θ)) y+4*deriv (deriv (mode p q y)) θ)=
      exp (-2*K p q*y)*cos (K p q*θ)*amplitude p q y:=by
  let k:=K p q
  have E(t:ℝ):HasDerivAt (fun u:ℝ↦exp (-2*k*u)) (-2*k*exp (-2*k*t)) t:=by
    convert (((hasDerivAt_id' t).const_mul (-2*k)).exp) using 1;ring
  have D(t:ℝ)(T:0 < t):HasDerivAt (fun u↦mode p q u θ)
      ((-2*k*exp (-2*k*t)*cos (k*θ))*measured p q t+
        (exp (-2*k*t)*cos (k*θ))*measured1 p q t) t:=
    ((E t).mul_const (cos (k*θ))).fun_mul (measured_d0 p q T)
  have J:deriv (fun t↦mode p q t θ)=ᶠ[𝓝 y] (fun t↦exp (-2*k*t)*cos (k*θ)*
    (measured1 p q t-2*k*measured p q t)):=by
    filter_upwards [lt_mem_nhds Y] with t T
    exact (D t T).deriv.trans (by ring)
  have dt:=((E y).mul_const (cos (k*θ))).fun_mul ((measured_d1 p q Y).sub ((measured_d0 p q Y).const_mul (2*k)))
  have c1(t:ℝ):HasDerivAt (mode p q y) (-k*sin (k*t)*exp (-2*k*y)*measured p q y) t:=by
    have C:= (Real.hasDerivAt_cos (k*t)).comp t ((hasDerivAt_id' t).const_mul k)
    convert ((C.const_mul (exp (-2*k*y))).mul_const (measured p q y)) using 1
    · funext u;unfold mode;change exp (-2*k*y)*cos (k*u)*measured p q y=_;rfl
    · ring
  have c2:HasDerivAt (fun t↦ -k*sin (k*t)*exp (-2*k*y)*measured p q y)
      (-k^2*cos (k*θ)*exp (-2*k*y)*measured p q y) θ:=by
    have C:= (Real.hasDerivAt_sin (k*θ)).comp θ ((hasDerivAt_id' θ).const_mul k)
    convert ((C.const_mul (-k)).mul_const (exp (-2*k*y))).mul_const (measured p q y) using 1
    · funext u; rfl
    · ring
  have JC:deriv (mode p q y)=(fun t↦ -k*sin (k*t)*exp (-2*k*y)*measured p q y):=
    funext (fun t↦(c1 t).deriv)
  rw [J.deriv_eq,JC]
  change y^2/4*(deriv _ y+4*deriv _ θ)=_
  erw [dt.deriv,c2.deriv]
  simp only [Pi.sub_apply,Pi.mul_apply]
  unfold amplitude k
  ring
#print axioms weighted_regular
#print axioms actual_measured
#print axioms actual_fourier_laplacian
end AdS5CFT4.Localization.InstantonRectangle
