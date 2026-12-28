import AdS5CFT4.Localization.RectangleRowFourier
import AdS5CFT4.Localization.MUVSeed
/-! # Uniform signed lattice projection on the full axion period
The original B₂ theta sum is integrated against a genuine cosine
character. The uniform quadratic-cost comparison on [0,1] controls
every lattice vector, including zero, and permits the actual
infinite signed sum/period integral exchange at arbitrary charge.
-/
noncomputable section
open Real Filter MeasureTheory UpperHalfPlane Set Matrix
open scoped Topology UpperHalfPlane
namespace AdS5CFT4.Localization.RectangleBorel
open DGWLattice IIBR4Lattice
abbrev unit := IIBR4Constant.unit

def vcost(y x:ℝ)(Y:0 < y)(v:Lattice):ℝ:=cost (point x y Y) v
theorem vcost_real(y x:ℝ)(Y:0 < y)(v:Lattice):
    vcost y x Y v=π/y*MUV.R (v 1) (v 0) x y:=by
  unfold vcost
  have H:=MUV.cost_real (point x y Y) v 1
  rw [mul_one] at H
  change cost (point x y Y) v=MUV.Q (v 1) (v 0) 1 x y at H
  rw [H];unfold MUV.Q;ring

theorem norm_compare(y x:ℝ)(Y:0 < y)(A:|x| ≤1)(v:Lattice):
    ‖MUV.plus (v 1) (v 0) 0 y‖≤(1+1/y)*‖MUV.plus (v 1) (v 0) x y‖:=by
  let m:ℝ:=v 1
  let n:ℝ:=v 0
  have E:=norm_add_le (MUV.plus m n 0 y-MUV.plus m n x y) (MUV.plus m n x y)
  rw [sub_add_cancel,MUV.displaced_x,zero_sub,abs_neg] at E
  have H:=mul_le_mul (MUV.n_norm m n x y Y) A (abs_nonneg _) (by positivity:0 ≤ ‖MUV.plus m n x y‖/y)
  change ‖MUV.plus m n 0 y‖≤(1+1/y)*‖MUV.plus m n x y‖
  apply E.trans
  convert add_le_add_right H ‖MUV.plus m n x y‖ using 1 <;>ring

theorem cost_compare(y x:ℝ)(Y:0 < y)(A:|x| ≤1)(v:Lattice):
    vcost y 0 Y v ≤ (1+1/y)^2*vcost y x Y v:=by
  simp_rw [vcost_real,←MUV.plus_sq]
  have E:=pow_le_pow_left₀ (norm_nonneg _) (norm_compare y x Y A v) 2
  have H:=mul_le_mul_of_nonneg_left E (by positivity:0≤π/y)
  rw [mul_pow] at H
  convert H using 1 <;>ring

def cap(y:ℝ)(Y:0 < y)(v:Lattice):ℝ:=48*(1+1/y)^4/(vcost y 0 Y v)^2
theorem cap_nonneg(y:ℝ)(Y:0 < y)(v:Lattice):0≤cap y Y v:=by unfold cap;positivity
theorem cap_sum(y:ℝ)(Y:0 < y):Summable (cap y Y):=by
  unfold cap vcost
  convert (MUV.cost_summable (point 0 y Y)).mul_left (48*(1+1/y)^4) using 1
  funext v;ring

theorem cell_bound(y x:ℝ)(Y:0 < y)(A:|x| ≤1)(v:Lattice):
    |cell (vcost y x Y v)| ≤cap y Y v:=by
  by_cases V:v=0
  · subst v;unfold vcost;rw [MUV.cost_origin];simp [cell,cap_nonneg]
  have P:0 < vcost y x Y v:=MUV.cost_ne (point x y Y) v V
  have Q:0 < vcost y 0 Y v:=MUV.cost_ne (point 0 y Y) v V
  have H:=cost_compare y x Y A v
  apply (bound P.le).trans
  unfold cap
  have E:=pow_le_pow_left₀ Q.le H 2
  rw [mul_pow,←pow_mul] at E
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_left E (by norm_num:0≤(48:ℝ))]

def vsrc(k:ℕ)(y:ℝ)(Y:0 < y)(v:Lattice)(x:ℝ):ℝ:=osc k x*cell (vcost y x Y v)
theorem src_bound(k:ℕ)(y:ℝ)(Y:0 < y)(v:Lattice){x:ℝ}(A:|x| ≤1):
    ‖vsrc k y Y v x‖≤cap y Y v:=by
  unfold vsrc
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (cell_bound y x Y A v)
theorem src_measurable(k:ℕ)(y:ℝ)(Y:0 < y)(v:Lattice):Measurable (vsrc k y Y v):=by
  have H:Measurable (fun x:ℝ↦vcost y x Y v):=by simp_rw [vcost_real];unfold MUV.R;fun_prop
  unfold vsrc
  exact (show Measurable (osc k) by unfold osc;fun_prop).mul (mc.comp H)
theorem src_int(k:ℕ)(y:ℝ)(Y:0 < y)(v:Lattice):Integrable (vsrc k y Y v) unit:=by
  apply (integrable_const (cap y Y v)).mono' (src_measurable k y Y v).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
  exact src_bound k y Y v (abs_le.mpr ⟨by linarith [A.1],A.2⟩)

theorem src_abs_sum(k:ℕ)(y:ℝ)(Y:0 < y):Summable (fun v:Lattice↦∫ x,‖vsrc k y Y v x‖ ∂unit):=by
  apply (cap_sum y Y).of_nonneg_of_le (fun _↦integral_nonneg (fun _↦norm_nonneg _))
  intro v
  calc
    _≤∫ _:ℝ,cap y Y v ∂unit:=by
      apply integral_mono_ae (src_int k y Y v).norm (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
      exact src_bound k y Y v (abs_le.mpr ⟨by linarith [A.1],A.2⟩)
    _=_:=by simp [unit, IIBR4Constant.unit,Measure.real,Real.volume_Ioc]

theorem cos_average_zero(k:ℕ)(K:0 < k):(∫x:ℝ,osc k x ∂unit)=0:=by
  have C:2*π*(k:ℝ)≠0:=by positivity
  rw [←intervalIntegral.integral_of_le zero_le_one]
  unfold osc
  rw [intervalIntegral.integral_comp_mul_left _ C]
  simp only [mul_zero, mul_one,smul_eq_mul,integral_cos,sin_zero,sub_zero]
  rw [show 2*π*(k:ℝ)=((2*k:ℕ):ℝ)*π by push_cast;ring,Real.sin_nat_mul_pi,mul_zero]

def thetaMode(k:ℕ)(y:ℝ)(Y:0 < y):ℝ:=∫x:ℝ,osc k x*theta (point x y Y) ∂unit
theorem actual_project(k:ℕ)(K:0 < k)(y:ℝ)(Y:0 < y):
    thetaMode k y Y=1/2*∑'v,∫x:ℝ,vsrc k y Y v x ∂unit:=by
  have I:=src_int k y Y
  have S:=src_abs_sum k y Y
  have P:Integrable (fun x:ℝ↦∑'v,vsrc k y Y v x) unit:=by
    apply (integrable_const (∑'v,cap y Y v)).mono' (Measurable.tsum (fun v↦src_measurable k y Y v)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
    have H(v:Lattice):‖vsrc k y Y v x‖≤cap y Y v:=src_bound k y Y v (abs_le.mpr ⟨by linarith [A.1],A.2⟩)
    have S0:Summable (fun v:Lattice↦‖vsrc k y Y v x‖):=(cap_sum y Y).of_nonneg_of_le (fun _↦norm_nonneg _) H
    exact (norm_tsum_le_tsum_norm S0).trans (S0.tsum_le_tsum H (cap_sum y Y))
  have E(x:ℝ):osc k x*theta (point x y Y)=osc k x/4+1/2*(∑'v,vsrc k y Y v x):=by
    unfold theta vsrc vcost
    rw [tsum_mul_left];ring
  have J:Integrable (osc k) unit:=((show Continuous (osc k) by unfold osc;fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  unfold thetaMode
  simp_rw [E]
  rw [integral_add (J.div_const _) (P.const_mul _),integral_div,integral_const_mul,
    cos_average_zero k K,zero_div,zero_add,←integral_tsum_of_summable_integral_norm I S]
#print axioms src_abs_sum
#print axioms actual_project
end AdS5CFT4.Localization.RectangleBorel
