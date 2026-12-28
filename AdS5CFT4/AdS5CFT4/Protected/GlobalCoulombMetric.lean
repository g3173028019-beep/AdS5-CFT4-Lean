import AdS5CFT4.Protected.GlobalCoulombCumulative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Actual global AdS5 metric in x=sin²ρ, external time and x
coordinate covectors with an orthonormal unit-S3 angular frame.
The true inverse metric component and volume determine both the
scalar KG charge and the Maxwell Gauss inverse kinetic weight. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoulomb
open Matrix Real
open scoped Matrix

def diagonal(L x:ℝ):Fin 5→ℝ:=![-L^2/(1-x),L^2/(4*x*(1-x)^2),
 L^2*x/(1-x),L^2*x/(1-x),L^2*x/(1-x)]
def g(L x:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (diagonal L x)
def inv(L x:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal fun i=>(diagonal L x i)⁻¹
def dens(L x:ℝ):ℝ:=L^5*x/(2*(1-x)^3)

lemma nonzero{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(i:Fin 5):diagonal L x i≠0:=by
 have H:0<1-x:=sub_pos.mpr h1
 fin_cases i <;>simp [diagonal,hL.ne',hx.ne',H.ne']

theorem true_inverse{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1):
 g L x*inv L x=1:=by
 rw [g,inv,Matrix.diagonal_mul_diagonal]
 ext i j;by_cases h:i=j
 · subst j;simp [nonzero hL hx h1]
 · simp [h]

theorem true_density{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1):
 (g L x).det= -(dens L x)^2 ∧ 0<dens L x:=by
 have H:0<1-x:=sub_pos.mpr h1
 constructor
 · rw [g,Matrix.det_diagonal]
   simp [diagonal,dens,Fin.prod_univ_succ]
   field_simp [hx.ne',H.ne'] <;> ring
 · unfold dens;positivity

theorem inverse_weights{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1):
 -(dens L x*inv L x 0 0)=L^3*x/(2*(1-x)^2) ∧
 -(dens L x*inv L x 0 0*inv L x 1 1)=2*L*x^2:=by
 have H:0<1-x:=sub_pos.mpr h1
 constructor <;> simp [dens,inv,diagonal] <;>field_simp [hL.ne',H.ne',hx.ne'] <;>ring

def angularArea:ℝ:=2*π^2
def groundNorm(L:ℝ)(n:ℕ):ℝ:=((n:ℝ)+1)/(angularArea*L^3)
def ground(L:ℝ)(n:ℕ)(x:ℝ):ℝ:=sqrt (groundNorm L n)*(1-x)^(((n:ℝ)+2)/2)

lemma ground_sq{L x:ℝ}(hL:0<L)(h1:x<1)(n:ℕ):
 ground L n x^2=groundNorm L n*(1-x)^(n+2):=by
 have H:0<1-x:=sub_pos.mpr h1
 have N:0<groundNorm L n:=by unfold groundNorm angularArea;positivity
 unfold ground
 rw [mul_pow,sq_sqrt N.le,←rpow_natCast ((1-x)^(((n:ℝ)+2)/2)) 2,
  ←rpow_mul H.le]
 norm_num
 left
 exact (by simpa only [Nat.cast_add,Nat.cast_ofNat] using Real.rpow_natCast (1-x) (n+2))

/-- The original KG charge uses 2ω with ω=Δ, actual time-metric
inverse and volume, and actual angular integration area. -/
def source(L:ℝ)(n:ℕ)(x:ℝ):ℝ:=
 2*((n:ℝ)+2)*angularArea*(-(dens L x*inv L x 0 0))*ground L n x^2
theorem actual_KG_charge{L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(n:ℕ):
 source L n x=rho n x:=by
 have H:0<1-x:=sub_pos.mpr h1
 unfold source
 rw [(inverse_weights hL hx h1).1,ground_sq hL h1]
 unfold groundNorm rho
 rw [pow_add]
 field_simp [Real.pi_ne_zero,hL.ne',H.ne',show angularArea≠0 by unfold angularArea;positivity] <;> ring

#print axioms true_inverse
#print axioms true_density
#print axioms inverse_weights
#print axioms actual_KG_charge
end AdS5CFT4.Protected.GlobalCoulomb
