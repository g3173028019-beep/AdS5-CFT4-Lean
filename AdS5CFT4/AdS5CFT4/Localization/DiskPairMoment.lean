import AdS5CFT4.Localization.DiskPairFarLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Exact first moment of the true two-disk separation kernel
The r,z coordinates are integrated over their genuine finite product
measure. The transverse mixed terms vanish through the *exact angular
integrals* of sine and cosine, not an ansatz discarding their signs.
This is the coefficient controlling the first subleading far-distance
term of the selected BF exchange.
-/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.DiskPairMoment
open DiskPairKernel DiskPairFarLimit
theorem angular_cos_zero:(∫φ,cos φ ∂line (2*π))=0:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by positivity : 0≤2*π),integral_cos,sin_two_pi,sin_zero,sub_self]
theorem sin_zero':(∫φ,sin φ ∂line (2*π))=0:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by positivity : 0≤2*π),integral_sin,Real.cos_zero,cos_two_pi,sub_self]
theorem xzero(R:ℝ):(∫p,x R p.1 p.2 ∂coord R)=0:=by
  change (∫p,radius R p.1*cos p.2 ∂(line R).prod (line (2*π)))=0
  rw [integral_prod_mul,angular_cos_zero,mul_zero]
theorem yzero(R:ℝ):(∫p,y R p.1 p.2 ∂coord R)=0:=by
  change (∫p,radius R p.1*sin p.2 ∂(line R).prod (line (2*π)))=0
  rw [integral_prod_mul,sin_zero',mul_zero]
theorem radpos {R z:ℝ}(R0:0<R)(Z:z∈Ioo (0:ℝ) R):radius R z≤R:=by
  have H:=radius_sq R0 Z
  apply (sq_le_sq₀ (sqrt_nonneg _) R0.le).mp
  change (radius R z)^2≤R^2
  rw [H];nlinarith [sq_nonneg z]
theorem rad_i {R:ℝ}(R0:0<R):Integrable (radius R) (line R):=by
  apply (integrable_const R).mono' (by unfold radius;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) R) measurableSet_Ioo] with z Z
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤radius R z from sqrt_nonneg _)]
  exact radpos R0 Z
theorem cos_i:Integrable cos (line (2*π)):=by
  apply (integrable_const (1:ℝ)).mono' continuous_cos.aestronglyMeasurable
  filter_upwards with φ
  rw [Real.norm_eq_abs,abs_le];exact ⟨neg_one_le_cos φ,cos_le_one φ⟩
theorem sin_i:Integrable sin (line (2*π)):=by
  apply (integrable_const (1:ℝ)).mono' continuous_sin.aestronglyMeasurable
  filter_upwards with φ
  rw [Real.norm_eq_abs,abs_le];exact ⟨neg_one_le_sin φ,sin_le_one φ⟩
theorem x_i {R:ℝ}(R0:0<R):Integrable (fun p:Coord ↦x R p.1 p.2) (coord R):=(rad_i R0).mul_prod cos_i
theorem y_i {R:ℝ}(R0:0<R):Integrable (fun p:Coord ↦y R p.1 p.2) (coord R):=(rad_i R0).mul_prod sin_i
def Fpair(R T:ℝ)(p:Pair):ℝ:=F R T p.1.1 p.2.1 p.1.2 p.2.2
theorem F_decompose {R T:ℝ}(R0:0<R)(T0:0<T){p:Pair}(P:p∈region R ×ˢ region T):
    Fpair R T p=R^2+T^2-2*(x R p.1.1 p.1.2*x T p.2.1 p.2.2)-2*(y R p.1.1 p.1.2*y T p.2.1 p.2.2):=by
  have X:(x R p.1.1 p.1.2)^2+(y R p.1.1 p.1.2)^2=R^2-p.1.1^2:=by
    unfold x y
    rw [←radius_sq R0 P.1.1]
    linear_combination (radius R p.1.1)^2*(sin_sq_add_cos_sq p.1.2)
  have Y:(x T p.2.1 p.2.2)^2+(y T p.2.1 p.2.2)^2=T^2-p.2.1^2:=by
    unfold x y
    rw [←radius_sq T0 P.2.1]
    linear_combination (radius T p.2.1)^2*(sin_sq_add_cos_sq p.2.2)
  unfold Fpair F planeSq
  nlinarith only [X,Y]
theorem F_i {R T:ℝ}(R0:0<R)(T0:0<T):Integrable (Fpair R T) (pair R T):=by
  apply (integrable_const (2*(R^2+T^2))).mono' (by unfold Fpair F planeSq x y radius;fun_prop)
  filter_upwards [pair_mem R T] with p P
  have H:=F_bound (φ:=p.1.2) (ψ:=p.2.2) R0 T0 P.1.1 P.2.1
  rw [Real.norm_eq_abs]
  change |F R T p.1.1 p.2.1 p.1.2 p.2.2|≤_
  rw [abs_of_nonneg H.1]
  exact H.2
theorem F_moment {R T:ℝ}(R0:0<R)(T0:0<T):
    (∫p,Fpair R T p ∂pair R T)=(R^2+T^2)*((2*π*R)*(2*π*T)):=by
  have A:Integrable (fun p:Pair ↦(2:ℝ)*(x R p.1.1 p.1.2*x T p.2.1 p.2.2)) (pair R T):=
    ((x_i R0).mul_prod (x_i T0)).const_mul _
  have B:Integrable (fun p:Pair ↦(2:ℝ)*(y R p.1.1 p.1.2*y T p.2.1 p.2.2)) (pair R T):=
    ((y_i R0).mul_prod (y_i T0)).const_mul _
  have I:(∫p,Fpair R T p ∂pair R T)=∫p,(R^2+T^2)-2*(x R p.1.1 p.1.2*x T p.2.1 p.2.2)-2*(y R p.1.1 p.1.2*y T p.2.1 p.2.2) ∂pair R T:=by
    apply integral_congr_ae
    filter_upwards [pair_mem R T] with p P
    exact F_decompose R0 T0 P
  have C:Integrable (fun p:Pair ↦R^2+T^2-2*(x R p.1.1 p.1.2*x T p.2.1 p.2.2)) (pair R T):=
    (integrable_const _).sub A
  have X:=integral_prod_mul (μ:=coord R) (ν:=coord T) (fun p:Coord ↦x R p.1 p.2) (fun p:Coord ↦x T p.1 p.2)
  have Y:=integral_prod_mul (μ:=coord R) (ν:=coord T) (fun p:Coord ↦y R p.1 p.2) (fun p:Coord ↦y T p.1 p.2)
  rw [I,integral_sub C B,integral_sub (integrable_const _) A,integral_const_mul,integral_const_mul,X,Y,xzero,xzero,yzero,yzero]
  simp only [mul_zero,sub_zero,integral_const,smul_eq_mul,pair_mass R0.le T0.le]
  ring
#print axioms xzero
#print axioms yzero
#print axioms F_moment
end AdS5CFT4.Localization.DiskPairMoment
