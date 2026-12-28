import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
/-! Jiang–Tseytlin 2402.07881v4 (2.1)-(2.13), two mixed normal
D3 fluctuations. Local unit AdS3 × S1 Lorentz chart, L⁴ stripped,
θ=π/2, ψ=worldvolume angle, φ=ψ+ε b. Both actual gradient slots
retained. C4 gauge contribution is cosh^4 u−1; next module. -/
noncomputable section
namespace AdS5CFT4.Moduli.GWSurfaceMixed
open Matrix Real Finset
open scoped BigOperators
abbrev V4:=Fin 4→ℝ
abbrev M4:=Matrix (Fin 4) (Fin 4) ℝ

def sig(i:Fin 4):ℝ:=if i=0 then -1 else 1
def e3(i:Fin 4):ℝ:=if i=3 then 1 else 0
def inner(a b:V4):ℝ:=∑i,(sig i*a i*b i)
def base(c:ℝ):M4:=diagonal (fun i=>c*sig i)
def gram(c t:ℝ)(a b:V4):M4:=base c+t • (vecMulVec e3 b+vecMulVec b e3)+t^2 • (vecMulVec a a+vecMulVec b b)
def originalGram(u t:ℝ)(a b:V4):M4:=
 base ((cosh u)^2)+((sinh u)^2-(cosh u)^2) • vecMulVec e3 e3+
 vecMulVec (fun i=>e3 i+t*b i) (fun i=>e3 i+t*b i)+t^2 • vecMulVec a a

theorem actual_pullback(u t:ℝ)(a b:V4):originalGram u t a b=gram ((cosh u)^2) t a b:=by
 have H:(sinh u)^2-(cosh u)^2= -1:=by nlinarith [cosh_sq_sub_sinh_sq u]
 ext i j
 simp [originalGram,gram,H,Matrix.vecMulVec_apply]
 ring

def rawU(a b:V4):Matrix (Fin 4) (Fin 3) ℝ:=fun i j=> ![a i,b i,e3 i] j
def U(c:ℝ)(a b:V4):Matrix (Fin 4) (Fin 3) ℝ:=fun i j=>sig i/c*rawU a b i j
def V(t:ℝ)(a b:V4):Matrix (Fin 3) (Fin 4) ℝ:=fun i j=> ![t^2*a j,t^2*b j+t*e3 j,t*b j] i
lemma baseU {c:ℝ}(hc:c≠0)(a b:V4):base c*U c a b=rawU a b:=by
 ext i j
 rw [base,Matrix.diagonal_mul]
 unfold U
 have H:sig i*sig i=1:=by by_cases h:i=0 <;>simp [sig,h]
 calc _=sig i*sig i*rawU a b i j:=by field_simp [hc] <;>ring
      _=_:=by rw [H,one_mul]
lemma actual_factor {c:ℝ}(hc:c≠0)(t:ℝ)(a b:V4):gram c t a b=base c*(1+U c a b*V t a b):=by
 rw [Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,baseU hc]
 ext i j
 simp [gram,rawU,V,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMulVec_apply]
 ring
lemma base_det(c:ℝ):(base c).det= -c^4:=by
 rw [base,Matrix.det_diagonal,Fin.prod_univ_four]
 norm_num [sig] <;>ring

def small(c t X Y Z a b:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
 !![t^2*X/c,t^2*Y/c,t^2*a/c;
    (t^2*Y+t*a)/c,(t^2*Z+t*b)/c,(t^2*b+t)/c;
    t*Y/c,t*Z/c,t*b/c]
lemma actual_small(c t:ℝ)(a b:V4):V t a b*U c a b=small c t (inner a a) (inner a b) (inner b b) (a 3) (b 3):=by
 ext i j
 fin_cases i <;>fin_cases j <;>
   simp [small,V,U,rawU,inner,sig,e3,Matrix.mul_apply,Fin.sum_univ_four,div_eq_mul_inv] <;>ring

def rem(c t X Y Z a b:ℝ):ℝ:=X/c+Z/c-Z/c^2+
 t*2*(X*b-Y*a)/c^2+t^2*((X*Z-Y^2)/c^2+(-X*Z+Y^2+X*b^2-2*Y*a*b+Z*a^2)/c^3)
lemma small_det {c:ℝ}(hc:c≠0)(t X Y Z a b:ℝ):
 (1+small c t X Y Z a b).det=(1+t*b/c)^2+t^2*rem c t X Y Z a b:=by
 rw [Matrix.det_fin_three]
 simp [small,Matrix.one_apply,rem]
 field_simp [hc] <;>ring

theorem actual_det {c:ℝ}(hc:c≠0)(t:ℝ)(a b:V4):
 -(gram c t a b).det=c^4*((1+t*b 3/c)^2+t^2*rem c t (inner a a) (inner a b) (inner b b) (a 3) (b 3)):=by
 rw [actual_factor hc,Matrix.det_mul,base_det,Matrix.det_one_add_mul_comm,actual_small,small_det hc]
 ring
#print axioms actual_pullback
#print axioms actual_factor
#print axioms actual_small
#print axioms actual_det
end AdS5CFT4.Moduli.GWSurfaceMixed
