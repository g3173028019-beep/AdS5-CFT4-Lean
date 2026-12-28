import AdS5CFT4.SUSY.InstantonTwistTripleDouble
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Actual affine propagator denominator on a complex null
light ray in the real Euclidean instanton moduli. A regular
small circle is chosen explicitly at each positive size and
center, not claimed uniform at the pointlike-instanton
boundary. This yields the genuine one/two light-ray selection
before moduli integration. -/
noncomputable section
namespace AdS5CFT4.SUSY.InstantonTwist
open Finset Metric Set Complex
open scoped Topology

abbrev E4:=Fin 4→ℝ
abbrev C4:=Fin 4→ℂ

def modA(ρ:ℝ)(x:E4):ℝ:=ρ^2+∑i:Fin 4,x i^2
def modB(n:C4)(x:E4):ℂ:=2*∑i:Fin 4,n i*(x i:ℂ)
def nullRay(n:C4):Prop:=∑i:Fin 4,n i^2=0
def rayDen(ρ:ℝ)(x:E4)(n:C4)(z:ℂ):ℂ:=
 (ρ:ℂ)^2+∑i:Fin 4,(z*n i-(x i:ℂ))^2
theorem actual_null_affine(ρ:ℝ)(x:E4)(n:C4)(z:ℂ)(hn:nullRay n):
 rayDen ρ x n z=(modA ρ x:ℂ)-modB n x*z:=by
 unfold rayDen modA modB nullRay at *
 simp only [Fin.sum_univ_four] at *
 push_cast
 linear_combination z^2*hn

lemma modA_pos(ρ:ℝ)(x:E4)(hρ:0<ρ):0<modA ρ x:=by
 unfold modA
 exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hρ) (sum_nonneg (fun i _=>sq_nonneg _))
def modRadius(ρ:ℝ)(x:E4)(n:C4):ℝ:=modA ρ x/(2*(‖modB n x‖+1))
lemma modRadius_pos(ρ:ℝ)(x:E4)(n:C4)(hρ:0<ρ):0<modRadius ρ x n:=by
 unfold modRadius
 exact div_pos (modA_pos ρ x hρ) (by positivity)
lemma mod_affine_regular(ρ:ℝ)(x:E4)(n:C4)(hρ:0<ρ):
 ∀z∈closedBall (0:ℂ) (modRadius ρ x n),(modA ρ x:ℂ)-modB n x*z≠0:=by
 intro z hz E
 have A:=modA_pos ρ x hρ
 have H:‖z‖≤modRadius ρ x n:=by simpa [mem_closedBall,dist_eq_norm] using hz
 have K:‖modB n x‖*modRadius ρ x n<modA ρ x:=by
   unfold modRadius
   rw [←mul_div_assoc]
   apply (div_lt_iff₀ (show 0<2*(‖modB n x‖+1) by positivity)).2
   nlinarith [mul_nonneg (norm_nonneg (modB n x)) A.le]
 have G:=congrArg norm (sub_eq_zero.mp E)
 rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos A,norm_mul] at G
 have L:=mul_le_mul_of_nonneg_left H (norm_nonneg (modB n x))
 linarith

def rayModuliProjection(ρ:ℝ)(x:E4)(n:C4)(S:ℕ):ℂ:=
 rayFolded (modA ρ x:ℂ) (modB n x) (modRadius ρ x n) S

theorem actual_ray_moduli_projection(ρ:ℝ)(x:E4)(n:C4)(S:ℕ)(hρ:0<ρ):
 rayModuliProjection ρ x n S=if S=2 then 6/(modA ρ x:ℂ)^6 else 0:=
 actual_instanton_light_ray_projection _ _ _ _ (modRadius_pos ρ x n hρ) (mod_affine_regular ρ x n hρ)

def modulusD(ρ:ℝ)(x y:E4):ℝ:=ρ^2+∑i:Fin 4,(x i-y i)^2
def D6ΔΔDensity(ρ:ℝ)(x p q:E4)(Δ:ℕ):ℂ:=
 (ρ:ℂ)^(2*Δ+1)/((modA ρ x:ℂ)^6*(modulusD ρ x p:ℂ)^Δ*(modulusD ρ x q:ℂ)^Δ)
def threeModuliProjected(ρ:ℝ)(x p q:E4)(n:C4)(S Δ:ℕ):ℂ:=
 rayModuliProjection ρ x n S*((ρ:ℂ)^(2*Δ+1)/((modulusD ρ x p:ℂ)^Δ*(modulusD ρ x q:ℂ)^Δ))
theorem actual_three_moduli_projection(ρ:ℝ)(x p q:E4)(n:C4)(S Δ:ℕ)(hρ:0<ρ):
 threeModuliProjected ρ x p q n S Δ=if S=2 then 6*D6ΔΔDensity ρ x p q Δ else 0:=by
 rw [threeModuliProjected,actual_ray_moduli_projection ρ x n S hρ]
 by_cases h:S=2
 · simp only [h,if_true,D6ΔΔDensity]
   simp only [div_eq_mul_inv,mul_inv_rev]
   ring
 · simp [h]

def D66Density(ρ:ℝ)(x y:E4):ℂ:=(ρ:ℂ)^7/((modA ρ x:ℂ)^6*(modulusD ρ x y:ℂ)^6)
def twoModuliProjected(ρ:ℝ)(x y:E4)(n:C4)(S T:ℕ):ℂ:=
 rayModuliProjection ρ x n S*rayModuliProjection ρ (fun i=>x i-y i) n T*(ρ:ℂ)^7
lemma modulusD_modA(ρ:ℝ)(x y:E4):modulusD ρ x y=modA ρ (fun i=>x i-y i):=rfl
theorem actual_two_moduli_projection(ρ:ℝ)(x y:E4)(n:C4)(S T:ℕ)(hρ:0<ρ):
 twoModuliProjected ρ x y n S T=if S=2∧T=2 then 36*D66Density ρ x y else 0:=by
 rw [twoModuliProjected,actual_ray_moduli_projection ρ x n S hρ,actual_ray_moduli_projection ρ _ n T hρ]
 by_cases h1:S=2 <;>by_cases h2:T=2 <;>simp [h1,h2,D66Density,modulusD_modA,div_eq_mul_inv,mul_inv_rev] <;>ring

#print axioms actual_null_affine
#print axioms mod_affine_regular
#print axioms actual_three_moduli_projection
#print axioms actual_two_moduli_projection
end AdS5CFT4.SUSY.InstantonTwist
