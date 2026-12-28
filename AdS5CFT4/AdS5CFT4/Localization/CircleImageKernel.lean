import Mathlib
/-! # True line integrals for D2/M2 periodic transverse Green profiles
The one-center harmonic profiles in seven/eight Cartesian transverse
directions are (r²+z²)^(-5/2) and (r²+z²)^(-3). To integrate the
literal circle image sum later, first evaluate their full-line
kernels without a table of integrals: actual derivative of
x(1+x²)^(-p), tail limits and absolute convergence give the
recurrence, starting from p=1/2 (nonintegrable primitive derivative's
first term vanishes) and the ordinary Cauchy integral p=1.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CircleImageKernel

def unit(p x:ℝ):ℝ:=(1+x^2)^(-p)
def primitive(p x:ℝ):ℝ:=x*unit p x
theorem unit_pos(p x:ℝ):0<unit p x:=by unfold unit;positivity
theorem unit_continuous(p:ℝ):Continuous (unit p):=by
  unfold unit
  apply Continuous.rpow_const (by fun_prop)
  intro x;left;positivity
theorem unit_integrable{p:ℝ}(P:1≤p):Integrable (unit p):=by
  apply integrable_inv_one_add_sq.mono' (unit_continuous p).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_pos (unit_pos p x),←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg x)) (by linarith)
theorem recurrence_point(p x:ℝ):unit p x=(1+x^2)*unit (p+1) x:=by
  unfold unit
  have H:0<1+x^2:=by positivity
  conv_rhs => enter [1];rw [←Real.rpow_one (1+x^2)]
  rw [←Real.rpow_add H]
  congr 1;ring
theorem primitive_derivative(p x:ℝ):
    HasDerivAt (primitive p) ((1-2*p)*unit p x+2*p*unit (p+1) x) x:=by
  have H:0<1+x^2:=by positivity
  have F:=((hasDerivAt_id' x).pow 2).const_add 1
  have G:=F.rpow_const (p:= -p) (Or.inl H.ne')
  have D:=(hasDerivAt_id' x).mul G
  unfold primitive
  convert D using 1
  · rfl
  · simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one]
    change (1-2*p)*unit p x+2*p*unit (p+1) x=
      unit p x+x*(2*x*(-p)*(1+x^2)^(-p-1))
    rw [show -p-1= -(p+1) by ring]
    change _=unit p x+x*(2*x*(-p)*unit (p+1) x)
    rw [recurrence_point p x];ring
theorem positive_factor(p:ℝ){x:ℝ}(X:0<x):
    primitive p x=x^(1-2*p)*(1+x⁻¹^2)^(-p):=by
  unfold primitive unit
  have Q:1+x^2=x^2*(1+x⁻¹^2):=by field_simp [X.ne'];ring
  rw [Q,Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast x 2,
    ←Real.rpow_mul X.le]
  -- x*x^(2*(-p)) combines into the actual power 1−2p.
  rw [←mul_assoc]
  conv_lhs => enter [1,1];rw [←Real.rpow_one x]
  rw [←Real.rpow_add X]
  congr 2 <;>ring
theorem remaining_factor_limit(p:ℝ):
    Tendsto (fun x:ℝ↦(1+x⁻¹^2)^(-p)) atTop (𝓝 1):=by
  have T:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_add 1
  have D:=T.rpow_const (p:= -p) (Or.inl (by norm_num))
  simpa using D
theorem primitive_half_top:Tendsto (primitive (1/2)) atTop (𝓝 1):=by
  apply (remaining_factor_limit (1/2)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  rw [positive_factor (1/2) X,show 1-2*(1/2:ℝ)=0 by norm_num,Real.rpow_zero,one_mul]
theorem primitive_top{p:ℝ}(P:1/2<p):Tendsto (primitive p) atTop (𝓝 0):=by
  have Q:Tendsto (fun x:ℝ↦x^(1-2*p)) atTop (𝓝 0):=by
    simpa only [show 1-2*p= -(2*p-1) by ring] using tendsto_rpow_neg_atTop (show 0<2*p-1 by linarith)
  have D:=Q.mul (remaining_factor_limit p)
  rw [zero_mul] at D
  apply D.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  rw [positive_factor p X]
theorem primitive_neg(p x:ℝ):primitive p (-x)= -primitive p x:=by
  simp [primitive,unit]
theorem primitive_bot_of_top{p a:ℝ}(H:Tendsto (primitive p) atTop (𝓝 a)):
    Tendsto (primitive p) atBot (𝓝 (-a)):=by
  have D:=(H.comp tendsto_neg_atBot_atTop).neg
  apply D.congr'
  filter_upwards [] with x
  simp [Function.comp_apply,primitive_neg]

theorem half_base:∫x:ℝ,unit (3/2) x=2:=by
  have H(x:ℝ):HasDerivAt (primitive (1/2)) (unit (3/2) x) x:=by
    convert primitive_derivative (1/2) x using 1
    norm_num
  have I:=integral_of_hasDerivAt_of_tendsto H (unit_integrable (by norm_num:1≤(3/2:ℝ)))
    (primitive_bot_of_top primitive_half_top) primitive_half_top
  norm_num at I ⊢;exact I
theorem integer_base:∫x:ℝ,unit 1 x=Real.pi:=by
  simpa [unit,Real.rpow_neg_one] using integral_univ_inv_one_add_sq
theorem integral_recurrence{p:ℝ}(P:1≤p):
    (∫x:ℝ,unit (p+1) x)=(2*p-1)/(2*p)*(∫x:ℝ,unit p x):=by
  have T:=primitive_top (show 1/2<p by linarith)
  have A:=unit_integrable P
  have B:=unit_integrable (show 1≤p+1 by linarith)
  have H:=integral_of_hasDerivAt_of_tendsto (primitive_derivative p) ((A.const_mul _).add (B.const_mul _))
    (primitive_bot_of_top T) T
  rw [neg_zero,sub_zero,integral_add (A.const_mul _) (B.const_mul _),integral_const_mul,integral_const_mul] at H
  have Z:2*p≠0:=by positivity
  field_simp [Z]
  linarith only [H]
theorem D2_integral:∫x:ℝ,unit (5/2) x=4/3:=by
  have H:=integral_recurrence (show 1≤(3/2:ℝ) by norm_num)
  rw [half_base] at H
  norm_num at H ⊢
  exact H
theorem M2_integral:∫x:ℝ,unit 3 x=3*Real.pi/8:=by
  have H:=integral_recurrence (show 1≤(1:ℝ) by norm_num)
  have G:=integral_recurrence (show 1≤(2:ℝ) by norm_num)
  rw [integer_base] at H
  norm_num at H G
  rw [G,H];ring

/-- Actual radius scaling of the full line profile. -/
def kernel(p r z:ℝ):ℝ:=(r^2+z^2)^(-p)
theorem kernel_scale(p:ℝ){r:ℝ}(R:0<r)(x:ℝ):
    kernel p r (r*x)=r^(-2*p)*unit p x:=by
  unfold kernel unit
  rw [show r^2+(r*x)^2=r^2*(1+x^2) by ring,Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_natCast r 2,←Real.rpow_mul R.le]
  congr 2 <;>ring
theorem kernel_as_scaled(p:ℝ){r:ℝ}(R:0<r)(z:ℝ):
    kernel p r z=r^(-2*p)*unit p (r⁻¹*z):=by
  have H:=kernel_scale p R (r⁻¹*z)
  simpa [←mul_assoc,mul_inv_cancel₀ R.ne'] using H
theorem kernel_integrable{p r:ℝ}(P:1≤p)(R:0<r):Integrable (kernel p r):=by
  rw [show kernel p r=(fun z:ℝ↦r^(-2*p)*unit p (r⁻¹*z)) by funext z;exact kernel_as_scaled p R z]
  exact ((unit_integrable P).comp_mul_left' (inv_ne_zero R.ne')).const_mul _
theorem kernel_integral(p:ℝ){r:ℝ}(R:0<r):
    (∫z:ℝ,kernel p r z)=r^(1-2*p)*(∫z:ℝ,unit p z):=by
  simp_rw [kernel_as_scaled p R]
  rw [integral_const_mul,Measure.integral_comp_mul_left]
  simp [abs_of_pos R]
  have E:r^(-(2*p))*r=r^(1-2*p):=by
    calc _ = r^(-(2*p))*r^(1:ℝ) := by rw [Real.rpow_one]
         _ = _ := by rw [←Real.rpow_add R];congr 1;ring
  rw [←mul_assoc,E]
#print axioms primitive_derivative
#print axioms D2_integral
#print axioms M2_integral
#print axioms kernel_integral
end AdS5CFT4.Localization.CircleImageKernel
