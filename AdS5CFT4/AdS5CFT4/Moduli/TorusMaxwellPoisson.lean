import AdS5CFT4.Moduli.TorusMaxwellHarmonic
import AdS5CFT4.Localization.SphereU1HeatSpectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Actual absolutely summable two-plane U(1) flux factor, and its
Poisson representation on the integer lattice. This is the compact
harmonic flux sum, not the full Maxwell quantum determinant. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusMaxwell
open Complex Real
open scoped Topology

abbrev Pair:=ℤ×ℤ

def thetaPair(x y:ℝ):ℂ:=∑'p:Pair,pairWeight x y p.1 p.2
def gaussianPair(x y:ℝ)(p:Pair):ℝ:=
  Real.exp (-π/y*(((p.2:ℝ)-x*(p.1:ℝ))^2+(y*(p.1:ℝ))^2))
def latticeTheta(x y:ℝ):ℝ:=∑'p:Pair,gaussianPair x y p

theorem real_gauss_sum {c:ℝ}(cp:0<c):Summable (fun p:Pair=>Real.exp (-c*((p.1:ℝ)^2+(p.2:ℝ)^2))) :=by
  have H:=Localization.SphereU1HeatSpectrum.gauss_sum cp
  have E:=H.mul_of_nonneg H (fun _=>(Real.exp_pos _).le) (fun _=>(Real.exp_pos _).le)
  exact E.congr (fun p=>by rw [←Real.exp_add];congr 1;ring)

theorem weight_norm (x y:ℝ)(m n:ℤ):
    ‖pairWeight x y m n‖=Real.exp (-π*y*((m:ℝ)^2+(n:ℝ)^2)):=by
  unfold pairWeight
  rw [Complex.norm_exp]
  simp only [Complex.add_re,Complex.ofReal_re]
  have E:(2*π*Complex.I*(x:ℂ)*m*n).re=0:=by
    simp [Complex.mul_re,Complex.mul_im]
  rw [E,add_zero]

theorem weight_summable (x:ℝ){y:ℝ}(yp:0<y):
    Summable (fun p:Pair=>‖pairWeight x y p.1 p.2‖):=by
  simp_rw [weight_norm]
  convert real_gauss_sum (c:=π*y) (mul_pos Real.pi_pos yp) using 1 <;>ring

theorem pair_summable (x:ℝ){y:ℝ}(yp:0<y):
    Summable (fun p:Pair=>pairWeight x y p.1 p.2):=
  (weight_summable x yp).of_norm

theorem gaussian_summable (x:ℝ){y:ℝ}(yp:0<y):Summable (gaussianPair x y):=by
  let c:=π*y/(2*y^2+1+2*x^2)
  have cp:0<c:=by unfold c;positivity
  apply (real_gauss_sum cp).of_nonneg_of_le (fun _=>(Real.exp_pos _).le)
  intro p
  apply Real.exp_le_exp.mpr
  let m:ℝ:=p.1
  let n:ℝ:=p.2
  have P:(2*y^2+1+2*x^2)>0:=by positivity
  have H:0≤2*(n-x*m)^2+2*x^2*m^2-n^2:=by nlinarith only [sq_nonneg (n-2*x*m)]
  have J:(2*y^2+1+2*x^2)*((n-x*m)^2+(y*m)^2)-y^2*(m^2+n^2)=
    (1+2*x^2)*(n-x*m)^2+y^2*(2*(n-x*m)^2+2*x^2*m^2-n^2)+2*y^4*m^2:=by ring
  have K:0≤(1+2*x^2)*(n-x*m)^2+y^2*(2*(n-x*m)^2+2*x^2*m^2-n^2)+2*y^4*m^2:=by positivity [H]
  rw [←J] at K
  change -π/y*((n-x*m)^2+(y*m)^2)≤-c*(m^2+n^2)
  unfold c
  simp only [neg_div,neg_mul]
  apply neg_le_neg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_div_iff₀ P yp).mpr
  have N:=mul_nonneg Real.pi_pos.le K
  nlinarith only [N]

theorem poisson_row (x:ℝ){y:ℝ}(yp:0<y)(m:ℤ):
    (∑'n:ℤ,pairWeight x y m n)=((Real.sqrt y)⁻¹:ℝ)*(∑'n:ℤ,(gaussianPair x y (m,n):ℂ)):=by
  have H:=Complex.tsum_exp_neg_quadratic (a:=(y:ℂ)) (by simpa using yp)
    (Complex.I*(x:ℂ)*(m:ℂ))
  have L(n:ℤ):pairWeight x y m n=
      (Real.exp (-π*y*(m:ℝ)^2):ℂ)*Complex.exp (-π*(y:ℂ)*(n:ℂ)^2+2*π*(Complex.I*x*m)*(n:ℂ)):=by
    unfold pairWeight
    rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring
  have I:Complex.I*(Complex.I*x*m)= -(x:ℂ)*m:=by ring_nf;rw [Complex.I_sq];ring
  have R(n:ℤ):Complex.exp (-π/(y:ℂ)*((n:ℂ)+Complex.I*(Complex.I*x*m))^2)=
      (Real.exp (-π/y*((n:ℝ)-x*m)^2):ℂ):=by
    rw [I,Complex.ofReal_exp];congr 1;push_cast;ring
  have S:(y:ℂ)^(1/2:ℂ)=(Real.sqrt y:ℂ):=by
    rw [Real.sqrt_eq_rpow]
    simpa using (Complex.ofReal_cpow yp.le (1/2:ℝ)).symm
  simp_rw [L]
  rw [tsum_mul_left,H,S]
  simp_rw [R]
  rw [←mul_assoc]
  have E(n:ℤ):(Real.exp (-π*y*(m:ℝ)^2):ℂ)*
    (Real.exp (-π/y*((n:ℝ)-x*m)^2):ℂ)=(gaussianPair x y (m,n):ℂ):=by
    unfold gaussianPair
    rw [←Complex.ofReal_mul,←Real.exp_add];congr 2;field_simp [yp.ne'] <;>ring
  simp only [Complex.ofReal_inv,one_div]
  rw [mul_comm (Real.exp _ :ℂ),mul_assoc,←tsum_mul_left]
  simp_rw [E]

theorem poisson_pair (x:ℝ){y:ℝ}(yp:0<y):
    thetaPair x y=((Real.sqrt y)⁻¹:ℝ)*(latticeTheta x y:ℂ):=by
  unfold thetaPair latticeTheta
  rw [(pair_summable x yp).tsum_prod]
  simp_rw [poisson_row x yp]
  rw [tsum_mul_left,(gaussian_summable x yp).tsum_prod]
  simp_rw [Complex.ofReal_tsum]

#print axioms weight_summable
#print axioms gaussian_summable
#print axioms poisson_row
#print axioms poisson_pair
end AdS5CFT4.Moduli.TorusMaxwell
