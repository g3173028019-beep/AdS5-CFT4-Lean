import AdS5CFT4.SUSY.HooftLineDisplacementMinimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual first two moments of the unit normal in the
measured physical monopole sphere chart dΩ=2 du dφ.
The improvement normal flux will integrate to zero, not
be dropped as an unmeasured contact term. -/
noncomputable section
open Matrix BigOperators Real MeasureTheory
namespace AdS5CFT4.SUSY.HooftLine
def sphereIntegral(f:ℝ→ℝ→ℝ):ℝ:=∫u in (0:ℝ)..1,∫φ in (0:ℝ)..(2*π),2*f u φ
def amp(u:ℝ):Fin 3→ℝ:=![ρ u,ρ u,1-2*u]
def trig(φ:ℝ):Fin 3→ℝ:=![cos φ,sin φ,1]
lemma n_split(u φ:ℝ)(i:Fin 3):n u φ i=amp u i*trig φ i:=by
 fin_cases i <;>simp [n,amp,trig]
lemma trig1(i:Fin 3):(∫φ in (0:ℝ)..(2*π),trig φ i)=if i=2 then 2*π else 0:=by
 fin_cases i <;>simp [trig,integral_cos,integral_sin,intervalIntegral.integral_const,smul_eq_mul]
lemma trig2(i j:Fin 3):(∫φ in (0:ℝ)..(2*π),trig φ i*trig φ j)=
 if i=j then (if i=2 then 2*π else π) else 0:=by
 fin_cases i <;>fin_cases j <;>simp [trig,←pow_two,integral_cos_sq,integral_sin_sq,integral_cos,integral_sin,intervalIntegral.integral_const,smul_eq_mul,integral_sin_mul_cos₁]
 · rw [show (fun φ:ℝ=>cos φ*sin φ)=fun φ=>sin φ*cos φ by funext φ;ring,integral_sin_mul_cos₁]
   simp
lemma quadInt(A B C:ℝ):
 (∫u in (0:ℝ)..1,A+B*u+C*u^2)=A+B/2+C/3:=by
 have D:∀x:ℝ,HasDerivAt (fun y=>A*y+B/2*y^2+C/3*y^3) (A+B*x+C*x^2) x:=by
  intro x
  convert ((((hasDerivAt_id x).const_mul A).add
   ((hasDerivAt_pow 2 x).const_mul (B/2))).add
   ((hasDerivAt_pow 3 x).const_mul (C/3))) using 1
  · rfl
  · norm_num;ring
 have F:Continuous (fun u:ℝ=>A+B*u+C*u^2):=by fun_prop
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x) (F.intervalIntegrable _ _)]
 norm_num
theorem actual_sphere_total:sphereIntegral (fun _ _=>1)=4*π:=by
 simp [sphereIntegral,intervalIntegral.integral_const,smul_eq_mul]
 ring
theorem actual_sphere_first(i:Fin 3):sphereIntegral (fun u φ=>n u φ i)=0:=by
 unfold sphereIntegral
 have E:∀u:ℝ,(∫φ in (0:ℝ)..(2*π),2*n u φ i)=
  2*amp u i*(if i=2 then 2*π else 0):=by
   intro u
   simp_rw [n_split]
   simp only [←mul_assoc,intervalIntegral.integral_const_mul,trig1]
 simp_rw [E]
 fin_cases i
 · change (∫u in (0:ℝ)..1,2*ρ u*0)=0
   simp
 · change (∫u in (0:ℝ)..1,2*ρ u*0)=0
   simp
 · change (∫u in (0:ℝ)..1,2*(1-2*u)*(2*π))=0
   have H:(fun u:ℝ=>2*(1-2*u)*(2*π))=fun u=>4*π+(-8*π)*u+0*u^2:=by funext u;ring
   rw [H,quadInt];ring
theorem actual_sphere_second(i j:Fin 3):sphereIntegral (fun u φ=>n u φ i*n u φ j)=4*π/3*kr3 i j:=by
 unfold sphereIntegral
 have E:∀u:ℝ,(∫φ in (0:ℝ)..(2*π),2*(n u φ i*n u φ j))=
  (2*amp u i*amp u j)*(if i=j then (if i=2 then 2*π else π) else 0):=by
   intro u
   have T:(fun φ=>2*(n u φ i*n u φ j))=fun φ=>(2*amp u i*amp u j)*(trig φ i*trig φ j):=by
    funext φ;rw [n_split,n_split];ring
   rw [T,intervalIntegral.integral_const_mul,trig2]
 simp_rw [E]
 by_cases h:i=j
 · subst j
   simp only [if_pos rfl,kr3,mul_one]
   have X:(∫u in (0:ℝ)..1,2*ρ u*ρ u*π)=4*π/3:=by
    have P:(∫u in (0:ℝ)..1,2*ρ u*ρ u*π)=(∫u in (0:ℝ)..1,8*π*u-8*π*u^2):=by
     apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
     intro u hu
     have T:=rho_square hu.1 hu.2
     unfold w at T
     linear_combination (2*π)*T
    rw [P]
    have Q:(fun u:ℝ=>8*π*u-8*π*u^2)=fun u=>0+8*π*u+(-8*π)*u^2:=by funext u;ring
    rw [Q,quadInt];ring
   have Z:(∫u in (0:ℝ)..1,2*(1-2*u)*(1-2*u)*(2*π))=4*π/3:=by
    have P:(fun u:ℝ=>2*(1-2*u)*(1-2*u)*(2*π))=fun u=>4*π+(-16*π)*u+16*π*u^2:=by funext u;ring
    rw [P,quadInt];ring
   fin_cases i
   · simpa [amp] using X
   · simpa [amp] using X
   · simpa [amp] using Z
 · simp [h,kr3]
#print axioms actual_sphere_total
#print axioms actual_sphere_first
#print axioms actual_sphere_second
end AdS5CFT4.SUSY.HooftLine
