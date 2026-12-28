import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Round S4 in north stereographic coordinates, Pestun arXiv:0712.2824
Appendix B. The conformal factor Ω below is e^Ω in that paper.
Check actual real directional derivatives of its sphere embedding
and the induced Gram, not merely assume a round conformal metric. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.PestunS4
abbrev X4:=Fin 4→ℝ
def sqNorm(x:X4):ℝ:=∑i:Fin 4,x i^2
def path(x:X4)(μ:Fin 4)(t:ℝ):X4:=fun i=>x i+if i=μ then t else 0
def den(r:ℝ)(x:X4):ℝ:=1+sqNorm x/(4*r^2)
def omega(r:ℝ)(x:X4):ℝ:=(den r x)⁻¹
def rootOmega(r:ℝ)(x:X4):ℝ:=Real.sqrt (omega r x)
def dOmega(r:ℝ)(x:X4)(μ:Fin 4):ℝ:=-(omega r x)^2*x μ/(2*r^2)
def logJet(r:ℝ)(x:X4)(μ:Fin 4):ℝ:= -omega r x*x μ/(2*r^2)

lemma sqNorm_nonneg(x:X4):0≤sqNorm x:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
lemma den_pos(r:ℝ)(x:X4):0<den r x:=by
 unfold den
 have H:=sqNorm_nonneg x
 positivity
lemma omega_pos(r:ℝ)(x:X4):0<omega r x:=inv_pos.mpr (den_pos r x)
lemma root_pos(r:ℝ)(x:X4):0<rootOmega r x:=Real.sqrt_pos.2 (omega_pos r x)
lemma omega_id{r:ℝ}(hr:0<r)(x:X4):
 omega r x*(sqNorm x+4*r^2)=4*r^2:=by
 have H:den r x*(4*r^2)=sqNorm x+4*r^2:=by
  unfold den
  field_simp [hr.ne']
  ring
 rw [←H,omega,←mul_assoc,inv_mul_cancel₀ (den_pos r x).ne',one_mul]

lemma path_zero(x:X4)(μ:Fin 4):path x μ 0=x:=by funext i;simp [path]
lemma path_coord(x:X4)(μ i:Fin 4):
 HasDerivAt (fun t=>path x μ t i) (if i=μ then 1 else 0) 0:=by
 by_cases E:i=μ
 · subst i;simpa [path] using (hasDerivAt_id' (0:ℝ)).const_add (x μ)
 · simpa [path,E] using hasDerivAt_const (0:ℝ) (x i)
lemma norm_path(x:X4)(μ:Fin 4)(t:ℝ):sqNorm (path x μ t)=sqNorm x+2*t*x μ+t^2:=by
 classical
 unfold sqNorm path
 simp_rw [add_sq,Finset.sum_add_distrib]
 simp [mul_ite,ite_pow]
 ring
lemma den_deriv(r:ℝ)(x:X4)(μ:Fin 4):
 HasDerivAt (fun t=>den r (path x μ t)) (x μ/(2*r^2)) 0:=by
 simp_rw [den,norm_path]
 have H:HasDerivAt (fun t:ℝ=>sqNorm x+2*t*x μ+t^2) (2*x μ) 0:=by
  have A:HasDerivAt (fun t:ℝ=>sqNorm x+2*t*x μ) (2*x μ) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (x μ)).const_add (sqNorm x)
  have B:HasDerivAt (fun t:ℝ=>t^2) 0 0:=by
    convert (hasDerivAt_id' (0:ℝ)).pow 2 using 1
    all_goals try rfl
    all_goals norm_num
  convert A.add B using 1
  all_goals try rfl
  all_goals simp
 convert (H.div_const (4*r^2)).const_add 1 using 1 <;> try rfl
 by_cases E:r=0
 · simp [E]
 · field_simp [E];ring
theorem omega_deriv(r:ℝ)(x:X4)(μ:Fin 4):
 HasDerivAt (fun t=>omega r (path x μ t)) (dOmega r x μ) 0:=by
 have H:= (den_deriv r x μ).inv (by rw [path_zero];exact (den_pos r x).ne')
 convert H using 1 <;> try rfl
 rw [path_zero,dOmega,omega,inv_pow]
 ring
theorem root_deriv(r:ℝ)(x:X4)(μ:Fin 4):
 HasDerivAt (fun t=>rootOmega r (path x μ t)) (logJet r x μ*rootOmega r x/2) 0:=by
 have H:HasDerivAt (fun t=>Real.sqrt (omega r (path x μ t))) (dOmega r x μ/(2*Real.sqrt (omega r (path x μ 0)))) 0:=
  (omega_deriv r x μ).sqrt (by rw [path_zero];exact (omega_pos r x).ne')
 convert H using 1 <;> try rfl
 rw [path_zero]
 unfold logJet rootOmega dOmega
 have Hsq:=Real.sq_sqrt (omega_pos r x).le
 field_simp [(Real.sqrt_pos.2 (omega_pos r x)).ne']
 rw [Hsq]
 ring

def embed(r:ℝ)(x:X4):Fin 5→ℝ:=
 Fin.lastCases (r*(2*omega r x-1)) (fun i=>omega r x*x i)
def tangent(r:ℝ)(x:X4)(μ:Fin 4):Fin 5→ℝ:=
 Fin.lastCases (2*r*dOmega r x μ) (fun i=>omega r x*(if i=μ then 1 else 0)+dOmega r x μ*x i)

theorem sphere_embed{r:ℝ}(hr:0<r)(x:X4):∑i:Fin 5,embed r x i^2=r^2:=by
 rw [Fin.sum_univ_castSucc]
 simp only [embed,Fin.lastCases_castSucc,Fin.lastCases_last,mul_pow,←Finset.mul_sum]
 have H:=omega_id hr x
 unfold sqNorm at H
 linear_combination omega r x*H

theorem actual_tangent(r:ℝ)(x:X4)(μ:Fin 4)(i:Fin 5):
 HasDerivAt (fun t=>embed r (path x μ t) i) (tangent r x μ i) 0:=by
 refine Fin.lastCases ?_ (fun j=>?_) i
 · simp only [embed,tangent,Fin.lastCases_last]
   convert ((((omega_deriv r x μ).const_mul 2).sub_const 1).const_mul r) using 1 <;> ring
 · simp only [embed,tangent,Fin.lastCases_castSucc]
   convert (omega_deriv r x μ).mul (path_coord x μ j) using 1
   simp [path_zero] <;> ring

theorem actual_gram{r:ℝ}(hr:0<r)(x:X4)(μ ν:Fin 4):
 ∑i:Fin 5,tangent r x μ i*tangent r x ν i=omega r x^2*(if μ=ν then 1 else 0):=by
 classical
 have P:(∑i:Fin 4,dOmega r x μ*x i*(dOmega r x ν*x i))=
    dOmega r x μ*dOmega r x ν*sqNorm x:=by
  unfold sqNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi;ring
 calc
  _=omega r x^2*(if μ=ν then 1 else 0)+omega r x*dOmega r x ν*x μ+
     omega r x*dOmega r x μ*x ν+dOmega r x μ*dOmega r x ν*(sqNorm x+4*r^2):=by
   rw [Fin.sum_univ_castSucc]
   simp only [tangent,Fin.lastCases_castSucc,Fin.lastCases_last]
   simp_rw [add_mul,mul_add,Finset.sum_add_distrib]
   rw [P]
   simp only [mul_ite,ite_mul,zero_mul,mul_zero,one_mul,mul_one]
   by_cases E:μ=ν
   · subst ν;simp;ring
   · simp [E,Ne.symm E];ring
  _=_:=by
   have Q:dOmega r x μ*dOmega r x ν*(sqNorm x+4*r^2)=omega r x^3*x μ*x ν/(r^2):=by
    unfold dOmega
    calc
     _=omega r x^3*x μ*x ν*(omega r x*(sqNorm x+4*r^2))/(4*r^4):=by field_simp [hr.ne'];ring
     _=_:=by rw [omega_id hr];field_simp [hr.ne'] <;> ring
   rw [Q]
   unfold dOmega
   field_simp [hr.ne']
   ring

#print axioms actual_tangent
#print axioms actual_gram
#print axioms root_deriv
end AdS5CFT4.SUSY.PestunS4
