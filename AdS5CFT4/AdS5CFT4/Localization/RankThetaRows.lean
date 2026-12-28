import AdS5CFT4.Localization.GapBorelPhysicalDictionary
import AdS5CFT4.Localization.DGWRankLattice
import AdS5CFT4.Localization.RectangleThetaUniform
/-! # True horizontal rows of the actual independent all-rank Jacobi theta lift
Use its exact rational kernel and genuine absolute lattice convergence.
The common IIB (1/q^{3/2}) row majorant controls the signed norm on
the full axion interval; no charged-mode identification is presumed.
-/
noncomputable section
open Real MeasureTheory UpperHalfPlane Set Function Filter
open scoped UpperHalfPlane Topology Matrix
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice IIBR4Lattice DGWLattice
abbrev unit:=IIBR4Constant.unit

def w(n:ℕ)(y a x:ℝ):ℝ:=rankCell n (π/y*(x^2+a^2))
def periodize(n:ℕ)(y a x:ℝ):ℝ:=∑'d:ℤ,w n y a (x+d)
def line(n:ℕ)(y:ℝ)(c:ℤ)(x:ℝ):ℝ:=periodize n y (c*y) (c*x)
def scale(n:ℕ)(y:ℝ):ℝ:=coefficientMass n*y/π^2
def cap(n:ℕ)(y:ℝ):ℝ:=scale n y/(y*sqrt y)

theorem coordinates(n:ℕ){y:ℝ}(h:0<y)(x:ℝ)(c d:ℤ):
    rankCell n (cost (point x y h) ![c,d])=w n y (c*y) (c*x+d):=by
  unfold cost EisensteinSeries.eisSummand w
  norm_num [point,Complex.sq_norm,Complex.normSq_apply] <;> congr 1 <;>push_cast <;>ring

theorem period(n:ℕ)(y a:ℝ):Periodic (periodize n y a) 1:=by
  intro t
  unfold periodize
  have H:=(Equiv.addRight (1:ℤ)).tsum_eq (fun d:ℤ↦w n y a (t+d))
  convert H using 1
  apply tsum_congr
  intro d
  congr 1
  change t+1+(d:ℝ)=t+((d+1:ℤ):ℝ)
  push_cast
  ring

@[fun_prop] theorem rankCell_measurable(n:ℕ):Measurable (rankCell n):=by
  unfold rankCell
  apply Measurable.ite (by measurability) measurable_const
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry DGWRankPolynomial.B
  fun_prop
theorem mline(n:ℕ)(y:ℝ)(c:ℤ):Measurable (line n y c):=by
  unfold line periodize w
  fun_prop

def vsrc(n:ℕ)(y:ℝ)(Y:0<y)(v:Lattice)(x:ℝ):ℝ:=rankCell n (cost (point x y Y) v)
def vcap(n:ℕ)(y:ℝ)(Y:0<y)(v:Lattice):ℝ:=coefficientMass n*(1+1/y)^4/(cost (point 0 y Y) v)^2

theorem vcap_nonneg(n:ℕ)(y:ℝ)(Y:0<y)(v:Lattice):0≤vcap n y Y v:=by
  unfold vcap
  positivity [mass_nonneg n]

theorem vcap_sum(n:ℕ)(y:ℝ)(Y:0<y):Summable (vcap n y Y):=by
  unfold vcap
  convert (MUV.cost_summable (point 0 y Y)).mul_left (coefficientMass n*(1+1/y)^4) using 1
  funext v
  ring

theorem vbound{n:ℕ}(N:2≤n)(y x:ℝ)(Y:0<y)(X:|x|≤1)(v:Lattice):
    |vsrc n y Y v x|≤vcap n y Y v:=by
  by_cases V:v=0
  · subst v
    unfold vsrc
    rw [MUV.cost_origin]
    simp [rankCell,vcap_nonneg]
  have P:0<cost (point x y Y) v:=MUV.cost_ne (point x y Y) v V
  have Q:0<cost (point 0 y Y) v:=MUV.cost_ne (point 0 y Y) v V
  have H:=RectangleBorel.cost_compare y x Y X v
  unfold RectangleBorel.vcost at H
  apply (cell_bound N P.le).trans
  unfold vcap
  have E:=pow_le_pow_left₀ Q.le H 2
  rw [mul_pow,←pow_mul] at E
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_left E (mass_nonneg n)]

theorem v_measurable(n:ℕ)(y:ℝ)(Y:0<y)(v:Lattice):Measurable (vsrc n y Y v):=by
  have C:Measurable (fun x:ℝ↦cost (point x y Y) v):=by
    change Measurable (RectangleBorel.vcost y · Y v)
    simp_rw [RectangleBorel.vcost_real]
    unfold MUV.R
    fun_prop
  unfold vsrc
  exact (rankCell_measurable n).comp C

theorem v_int{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y)(v:Lattice):Integrable (vsrc n y Y v) unit:=by
  apply (integrable_const (vcap n y Y v)).mono' (v_measurable n y Y v).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
  rw [Real.norm_eq_abs]
  exact vbound N y x Y (abs_le.mpr ⟨by linarith [A.1],A.2⟩) v

theorem v_abs_sum{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y):
    Summable (fun v:Lattice↦∫x,‖vsrc n y Y v x‖ ∂unit):=by
  apply (vcap_sum n y Y).of_nonneg_of_le (fun _↦integral_nonneg (fun _↦norm_nonneg _))
  intro v
  calc
    _≤∫_:ℝ,vcap n y Y v ∂unit:=by
      apply integral_mono_ae (v_int N y Y v).norm (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
      rw [Real.norm_eq_abs]
      exact vbound N y x Y (abs_le.mpr ⟨by linarith [A.1],A.2⟩) v
    _=_:=by simp [unit,IIBR4Constant.unit,Measure.real,Real.volume_Ioc]

def actualMean(n:ℕ)(y:ℝ)(Y:0<y):ℝ:=∫x in (0:ℝ)..1,rankTheta n (point x y Y)

theorem project{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y):
    actualMean n y Y=(1/2)*(∫t in Ioi (0:ℝ),DGWRankPolynomial.B n t)+
      (1/2)*∑'v,∫x,vsrc n y Y v x ∂unit:=by
  have I:=v_int N y Y
  have S:=v_abs_sum N y Y
  have P:Integrable (fun x:ℝ↦∑'v,vsrc n y Y v x) unit:=by
    apply (integrable_const (∑'v,vcap n y Y v)).mono' (Measurable.tsum (fun v↦v_measurable n y Y v)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x A
    have H(v:Lattice):‖vsrc n y Y v x‖≤vcap n y Y v:=by rw [Real.norm_eq_abs];exact vbound N y x Y (abs_le.mpr ⟨by linarith [A.1],A.2⟩) v
    have S0:Summable (fun v:Lattice↦‖vsrc n y Y v x‖):=(vcap_sum n y Y).of_nonneg_of_le (fun _↦norm_nonneg _) H
    exact (norm_tsum_le_tsum_norm S0).trans (S0.tsum_le_tsum H (vcap_sum n y Y))
  unfold actualMean
  rw [intervalIntegral.integral_of_le zero_le_one]
  have E(x:ℝ):rankTheta n (point x y Y)=(1/2)*(∫t in Ioi (0:ℝ),DGWRankPolynomial.B n t)+(1/2)*∑'v,vsrc n y Y v x:=rfl
  simp_rw [E]
  change (∫x:ℝ,(1/2)*(∫t in Ioi (0:ℝ),DGWRankPolynomial.B n t)+(1/2)*∑'v,vsrc n y Y v x ∂unit)=_
  rw [integral_add (integrable_const _) (P.const_mul _),integral_const_mul,integral_const_mul,←integral_tsum_of_summable_integral_norm I S]
  simp [unit,IIBR4Constant.unit,Measure.real,Real.volume_Ioc]

theorem row_integral{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y)(c:ℤ):
    (∫x,line n y c x ∂unit)=∑'d:ℤ,∫x,vsrc n y Y ![c,d] x ∂unit:=by
  have I(d:ℤ):Integrable (vsrc n y Y ![c,d]) unit:=v_int N y Y _
  have S:Summable (fun d:ℤ↦∫x,‖vsrc n y Y ![c,d] x‖ ∂unit):=
    (v_abs_sum N y Y).comp_injective (fun i j H↦by have E:=congrArg (fun v:Lattice↦v 1) H;simpa using E)
  have E(x:ℝ):line n y c x=∑'d:ℤ,vsrc n y Y ![c,d] x:=by
    unfold line periodize vsrc
    apply tsum_congr
    intro d
    exact (coordinates n Y x c d).symm
  simp_rw [E]
  rw [←integral_tsum_of_summable_integral_norm I S]

theorem row_group{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y):
    (∑'v,∫x,vsrc n y Y v x ∂unit)=∑'c:ℤ,∫x,line n y c x ∂unit:=by
  let F(v:Lattice):ℝ:=∫x,vsrc n y Y v x ∂unit
  have S:Summable F:=(v_abs_sum N y Y).of_norm_bounded (fun v↦norm_integral_le_integral_norm _)
  have H:Summable (fun v:ℤ×ℤ↦F ![v.1,v.2]):=by
    refine (finTwoArrowEquiv ℤ).summable_iff.mp (S.congr (fun v↦?_))
    simp [show ![v 0,v 1]=v from List.ofFn_inj.mp rfl]
  change (∑'v,F v)=_
  rw [←(finTwoArrowEquiv ℤ).symm.tsum_eq F,finTwoArrowEquiv_symm_apply,H.tsum_prod]
  apply tsum_congr
  intro c
  exact (row_integral N y Y c).symm

#print axioms project
#print axioms row_group
end AdS5CFT4.Localization.RankTheta
