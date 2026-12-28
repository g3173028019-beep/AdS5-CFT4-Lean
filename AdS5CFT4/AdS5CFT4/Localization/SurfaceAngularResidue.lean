import Mathlib
/-! # The maximally charged D3 surface one-point vertex: its genuine angular integral
Translate the complex integration plane to the center of its radial denominator.
Circle inversion turns the apparent mixed holomorphic/antiholomorphic insertion
into a single Cauchy kernel. Whether the pole is inside matters: the contribution
from all radii beyond the displacement vanishes identically. -/
open Real Complex Metric Set
open scoped Topology ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.SurfaceAngularResidue
def weight (m:ℕ) (w:ℂ):=(conj w)^m/w
def pole (a r:ℝ):ℂ:=-(r:ℂ)/(a:ℂ)
def num (m:ℕ) (a r:ℝ) (z:ℂ):=((a:ℂ)+(r:ℂ)*z)^m/(a:ℂ)
def source (m:ℕ) (a r:ℝ) (z:ℂ):=weight m ((a:ℂ)+(r:ℂ)*z)
def transformed (m:ℕ) (a r:ℝ) (z:ℂ):=((z-(0:ℂ))/(z-pole a r)) • num m a r z
private theorem change_angle {a:ℝ} (A:0<a) (r:ℝ) (m:ℕ):
    circleAverage (source m a r) 0 1=circleAverage (transformed m a r) 0 1 := by
  rw [←circleAverage_zero_one_congr_inv (f:=source m a r)]
  apply circleAverage_congr_sphere;intro z Z
  have N:‖z‖=1:=by simpa [mem_sphere] using Z
  have NZ:z≠0:=fun h ↦by simp [h] at N
  have C:(conj z⁻¹)=z:=by rw [Complex.inv_eq_conj N];simp
  unfold source weight transformed pole num
  simp only [map_add,map_mul,conj_ofReal,C,sub_zero,smul_eq_mul]
  have A₀:(a:ℂ)≠0:=by exact_mod_cast A.ne'
  rw [show (a:ℂ)+(r:ℂ)*z⁻¹=((a:ℂ)*z+(r:ℂ))/z by field_simp [NZ],
      show z-(-(r:ℂ)/(a:ℂ))=((a:ℂ)*z+(r:ℂ))/(a:ℂ) by field_simp [A₀];ring]
  by_cases W:(a:ℂ)*z+(r:ℂ)=0
  · simp [W]
  · field_simp [A₀,NZ,W] <;>ring
private theorem pole_norm {a r:ℝ} (A:0<a) (R:0≤r):‖pole a r‖=r/a:=by
  simp [pole,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R,abs_of_pos A]
theorem inside {a r:ℝ} (A:0<a) (R:0≤r) (LT:r<a) (m:ℕ):
    circleAverage (source m a r) 0 1=(((a:ℂ)-(r:ℂ)^2/(a:ℂ))^m/(a:ℂ)) := by
  have P:pole a r∈ball (0:ℂ) |(1:ℝ)|:=by rw [abs_one,mem_ball,dist_zero_right,pole_norm A R];exact (div_lt_one A).2 LT
  have H:Differentiable ℂ (num m a r):=by unfold num;fun_prop
  rw [change_angle A]
  have T:=DiffContOnCl.circleAverage_smul_div (c:=(0:ℂ)) (R:=(1:ℝ)) (f:=num m a r) H.diffContOnCl P
  change circleAverage (transformed m a r) 0 1=num m a r (pole a r) at T
  rw [T];unfold num pole;ring
theorem outside {a r:ℝ} (A:0<a) (LT:a<r) (m:ℕ):
    circleAverage (source m a r) 0 1=0 := by
  have P:1<‖pole a r‖:=by rw [pole_norm A (A.trans LT).le];exact (one_lt_div A).2 LT
  have hh:∀x∈closedBall (0:ℂ) |(1:ℝ)|,x-pole a r≠0 := by
    rintro x h E;have S:=sub_eq_zero.mp E;subst x
    simp [mem_closedBall] at h;linarith
  have H:DifferentiableOn ℂ (transformed m a r) (closedBall (0:ℂ) |(1:ℝ)|):=by
    unfold transformed num;simp only [smul_eq_mul,sub_zero]
    fun_prop (disch:=exact hh)
  have T:DiffContOnCl ℂ (transformed m a r) (ball 0 |(1:ℝ)|):=H.mono closure_ball_subset_closedBall |>.diffContOnCl
  rw [change_angle A,T.circleAverage];simp [transformed]
#print axioms inside
#print axioms outside
end AdS5CFT4.Localization.SurfaceAngularResidue

