import AdS5CFT4.Moduli.D3ShellStripMomentum

/-! A regular turning-point parameter r=m(1+t²), t>0. The true strip
branch horizontal velocity in this parameter is bounded by an
integrable rational function. This avoids treating the radial slope
at the turning point as an ordinary nonsingular derivative. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Strip
open Real Set MeasureTheory
open scoped Interval

def radial (m t:ℝ):ℝ:=m*(1+t^2)
def regVelocity (Q R m t:ℝ):ℝ:=2*m*t*slope Q R m (radial m t)
def prefactor (Q R m:ℝ):ℝ:=2*m*sqrt Q/(max R m)^2

theorem radial_jet (m t:ℝ):HasDerivAt (radial m) (2*m*t) t:=by
  convert ((((hasDerivAt_id t).fun_pow 2).const_add 1).const_mul m) using 1
  · funext s; simp [radial] <;> ring
  · simp;ring

theorem radial_gt {m t:ℝ}(mp:0<m)(tp:0<t):m<radial m t:=by
  unfold radial
  nlinarith only [mul_pos mp (pow_pos tp 2)]

theorem sqrtWarp {Q R r:ℝ}(qp:0<Q):
    sqrt (radialWarp Q R r)=sqrt Q/(max R r)^2:=by
  unfold radialWarp
  rw [sqrt_div qp.le,show max R r^4=(max R r^2)^2 by ring,sqrt_sq (sq_nonneg _)]

theorem denominator_bound {Q R m t:ℝ}(qp:0<Q)(mp:0<m)(tp:0<t):
    (1+t^2)*t≤sqrt ((weight Q R (radial m t)/weight Q R m)^2-1):=by
  let x:=1+t^2
  let A:=weight Q R (radial m t)/weight Q R m
  have xp:1≤x:=by unfold x;linarith [sq_nonneg t]
  have H:=weight_ratio qp mp (radial_gt mp tp).le (R:=R)
  have E:radial m t/m=x:=by unfold radial x;field_simp [mp.ne'] <;>ring
  rw [E] at H
  change x^3≤A at H
  have An:0≤A:=(by positivity : 0≤x^3).trans H
  have h2:x^6≤A^2:=by
    simpa [←pow_mul] using pow_le_pow_left₀ (by positivity : 0≤x^3) H 2
  have U:x^3≤x^6:=pow_le_pow_right₀ xp (by decide)
  have V:1≤x^2:=by simpa using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) xp 2
  have T:(x*t)^2≤A^2-1:=by
    have I:(x*t)^2=x^3-x^2:=by unfold x;ring
    linarith only [I,h2,U,V]
  change x*t≤sqrt (A^2-1)
  apply (sq_le_sq₀ (mul_nonneg (by linarith) tp.le) (sqrt_nonneg _)).mp
  rw [sq_sqrt (le_trans (sq_nonneg _) T)]
  exact T

theorem regVelocity_nonneg {Q R m t:ℝ}(qp:0<Q)(mp:0<m)(tp:0<t):
    0≤regVelocity Q R m t:=by
  unfold regVelocity
  exact mul_nonneg (by positivity) (slope_pos qp mp (radial_gt mp tp)).le

theorem velocity_bound {Q R m t:ℝ}(qp:0<Q)(mp:0<m)(tp:0<t):
    regVelocity Q R m t≤prefactor Q R m/(1+t^2):=by
  let x:=1+t^2
  let r:=radial m t
  let M:=max R m
  have xp:0<x:=by unfold x;positivity
  have MR:M≤max R r:=max_le_max le_rfl (radial_gt mp tp).le
  have Mp:0<M:=String.max_pos R mp
  have rp:0<r:=mp.trans (radial_gt mp tp)
  have An:0<max R r:=String.max_pos R rp
  have W:sqrt (radialWarp Q R r)≤sqrt Q/M^2:=by
    rw [sqrtWarp qp]
    exact div_le_div_of_nonneg_left (sqrt_nonneg _)
      (pow_pos Mp _) (pow_le_pow_left₀ Mp.le MR _)
  have K:=denominator_bound (R:=R) qp mp tp
  have Kp:0<x*t:=mul_pos xp tp
  have Kd:=Kp.trans_le K
  unfold regVelocity slope
  change 2*m*t*(sqrt (radialWarp Q R r)/sqrt ((weight Q R r/weight Q R m)^2-1))≤_
  calc
    _≤2*m*t*(sqrt Q/M^2/(x*t)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_right W Kd.le).trans
        (div_le_div_of_nonneg_left (by positivity) Kp K)
    _=_:=by unfold prefactor x M;field_simp [Mp.ne',tp.ne',xp.ne'] <;>ring

theorem prefactor_bounds {Q R m:ℝ}(qp:0<Q)(Rp:0<R)(mp:0<m):
    prefactor Q R m≤2*sqrt Q/R ∧
    prefactor Q R m≤2*sqrt Q/m ∧
    prefactor Q R m≤2*m*sqrt Q/R^2:=by
  let M:=max R m
  have Mp:0<M:=String.max_pos R mp
  have RM:R≤M:=le_max_left _ _
  have mM:m≤M:=le_max_right _ _
  change 2*m*sqrt Q/M^2≤2*sqrt Q/R ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · apply (div_le_div_iff₀ (pow_pos Mp _) Rp).mpr
    have J:m*R≤M^2:=by
      simpa [pow_two] using mul_le_mul mM RM Rp.le Mp.le
    nlinarith only [mul_le_mul_of_nonneg_left J (sqrt_nonneg Q)]
  · unfold prefactor
    apply (div_le_div_iff₀ (pow_pos Mp _) mp).mpr
    have J:m^2≤M^2:=pow_le_pow_left₀ mp.le mM _
    nlinarith only [mul_le_mul_of_nonneg_left J (sqrt_nonneg Q)]
  · unfold prefactor
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos Rp _)
      (pow_le_pow_left₀ Rp.le RM _)

#print axioms denominator_bound
#print axioms velocity_bound
#print axioms prefactor_bounds
end AdS5CFT4.Moduli.UniformShell.Strip
