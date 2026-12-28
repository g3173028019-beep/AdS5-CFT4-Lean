import AdS5CFT4.Gauge.MassThermalEulerIntegral
/-! BF-bound logarithmic source. At a=1/2 the actual zero-balanced
Euler integral is compared to the elementary boundary-layer integral
1/sqrt(v(v+x)), v=1-u. Their difference is bounded independently of
0<x<1 by an integrable function; thus the true logarithmic coefficient
is obtained without assuming a zero-balanced connection formula. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology
def refLayer(x u:ℝ):ℝ:=1/(sqrt (1-u)*sqrt (1-u+x))
def bfKernel(x u:ℝ):ℝ:=kernel (1/2) 0 (1-x) u
def errorBound(u:ℝ):ℝ:=2+2*u^(-1/2:ℝ)

theorem actual_BF_kernel {x u:ℝ}(hx:0<x)(hu:u∈Ioo (0:ℝ) 1):
    bfKernel x u=1/(sqrt u*sqrt (1-u)*sqrt (1-u+x*u)):=by
  have hp:0<1-u+x*u:=add_pos (sub_pos.mpr hu.2) (mul_pos hx hu.1)
  unfold bfKernel kernel
  simp only [Nat.cast_zero,add_zero]
  rw [show (1/2:ℝ)-1= -(1/2) by ring,show 1-(1-x)*u=1-u+x*u by ring]
  simp only [rpow_neg hu.1.le,rpow_neg (sub_pos.mpr hu.2).le,rpow_neg hp.le,←sqrt_eq_rpow]
  ring

theorem uniform_BF_difference {x u:ℝ}(hx:0<x)(hu:u∈Ioo (0:ℝ) 1):
    0≤bfKernel x u-refLayer x u ∧ bfKernel x u-refLayer x u≤errorBound u:=by
  have up:0<u:=hu.1
  have vp:0<1-u:=sub_pos.mpr hu.2
  have hp:0<1-u+x*u:=add_pos vp (mul_pos hx up)
  have qp:0<1-u+x:=add_pos vp hx
  let A:=sqrt u
  let B:=sqrt (1-u)
  let C:=sqrt (1-u+x*u)
  let D:=sqrt (1-u+x)
  have ha:0<A:=sqrt_pos.2 up
  have hb:0<B:=sqrt_pos.2 vp
  have hc:0<C:=sqrt_pos.2 hp
  have hd:0<D:=sqrt_pos.2 qp
  have a2:A^2=u:=sq_sqrt up.le
  have b2:B^2=1-u:=sq_sqrt vp.le
  have c2:C^2=1-u+x*u:=sq_sqrt hp.le
  have d2:D^2=1-u+x:=sq_sqrt qp.le
  have h1:A≤1:=by
    dsimp [A];simpa using sqrt_le_sqrt hu.2.le
  have h2:C≤D:=by
    dsimp [C,D];apply sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hu.2.le hx.le]
  have J:A*C≤D:=calc
    _≤1*C:=mul_le_mul_of_nonneg_right h1 hc.le
    _≤_:=by simpa using h2
  have AC:u*D≤A*C:=by
    have e:(A*D)^2≤C^2:=by rw [mul_pow,a2,d2,c2];nlinarith [sq_nonneg (1-u)]
    have c:A*D≤C:=(sq_le_sq₀ (mul_nonneg ha.le hd.le) hc.le).mp e
    have k:=mul_le_mul_of_nonneg_left c ha.le
    rwa [←mul_assoc,←pow_two,a2] at k
  have vb:B≤C:=by dsimp [B,C];apply sqrt_le_sqrt;linarith [mul_nonneg hx.le up.le]
  have vd:B≤D:=by dsimp [B,D];apply sqrt_le_sqrt;linarith
  rw [actual_BF_kernel hx hu,refLayer]
  change 0≤1/(A*B*C)-1/(B*D) ∧ 1/(A*B*C)-1/(B*D)≤errorBound u
  have lower:1/(B*D)≤1/(A*B*C):=by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left J hb.le]
  refine ⟨sub_nonneg.mpr lower,?_⟩
  by_cases h:u≥1/2
  · have upper:1/(A*B*C)≤1/(u*(B*D)):=by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left AC hb.le]
    have R:1/(B*D)≤1/(1-u):=by
      apply one_div_le_one_div_of_le vp
      rw [←b2];nlinarith only [mul_le_mul_of_nonneg_left vd hb.le]
    have E:1/(A*B*C)-1/(B*D)≤2:=by
      calc
        _≤1/(u*(B*D))-1/(B*D):=sub_le_sub_right upper _
        _=(1-u)/u*(1/(B*D)):=by field_simp [up.ne',hb.ne',hd.ne'] <;>ring
        _≤(1-u)/u*(1/(1-u)):=mul_le_mul_of_nonneg_left R (div_nonneg vp.le up.le)
        _=1/u:=by field_simp [up.ne',vp.ne']
        _≤2:=by exact (div_le_iff₀ up).mpr (by linarith)
    exact E.trans (by unfold errorBound;have p:=rpow_pos_of_pos up (-1/2:ℝ);linarith)
  · have R:1/(A*B*C)≤2/A:=by
      have bprod:1/2≤B*C:=by
        have E:=mul_le_mul_of_nonneg_left vb hb.le
        rw [←pow_two,b2] at E
        linarith
      calc
        _≤1/(A*(1/2)):=one_div_le_one_div_of_le (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left bprod ha.le])
        _= _:=by ring
    unfold errorBound
    rw [show (-1/2:ℝ)= -(1/2) by ring,rpow_neg up.le,←sqrt_eq_rpow]
    change _≤2+2*A⁻¹
    have p:0<1/(B*D):=by positivity
    simp only [div_eq_mul_inv] at R p ⊢
    linarith

theorem refLayer_integrable {x:ℝ}(hx:0<x):Integrable (refLayer x) mu:=by
  apply ((betaWeight_integrable (a:=1) (b:=1/2) (by norm_num) (by norm_num)).const_mul
      ((sqrt x)⁻¹)).mono' ((by unfold refLayer;fun_prop : Measurable (refLayer x))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
  have p:0<sqrt (1-u):=sqrt_pos.2 (sub_pos.mpr hu.2)
  have q:0<sqrt (1-u+x):=sqrt_pos.2 (by linarith [hu.2])
  have le: sqrt x≤sqrt (1-u+x):=sqrt_le_sqrt (by linarith [hu.2])
  rw [Real.norm_eq_abs,abs_of_pos (by unfold refLayer;positivity)]
  unfold refLayer betaWeight
  norm_num [rpow_neg (sub_pos.mpr hu.2).le,←sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right (inv_le_inv₀ q (sqrt_pos.2 hx) |>.mpr le) (inv_nonneg.mpr p.le)
#print axioms actual_BF_kernel
#print axioms uniform_BF_difference
#print axioms refLayer_integrable
end AdS5CFT4.Gauge.MassThermal
