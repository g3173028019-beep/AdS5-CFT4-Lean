import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Real stationary planar 4d conformal first-derivative
hydrodynamic shock (not gravitational null chaos shock).
Shock rest frame, x is flow direction, w=u^x and γ=√(1+w²).
The local Landau constitutive relation with η≥0 is a standard
hydrodynamic EFT input. Actual velocity jets, metric projection,
shear tensor and stress flux are computed independently.
Physical reliability is weak gradients, not arbitrary strong
microscopic shocks; cf. arXiv:1004.3803v2. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real
abbrev I:=Fin 4
def γ(w:ℝ):ℝ:=sqrt (1+w^2)
theorem γpos(w:ℝ):0<γ w:=by unfold γ;positivity
theorem γsq(w:ℝ):γ w^2=1+w^2:=by unfold γ;rw [sq_sqrt (by positivity)]
theorem γjet(w:ℝ):HasDerivAt γ (w/γ w) w:=by
  unfold γ
  apply (((hasDerivAt_pow 2 w).const_add 1).sqrt (by positivity : 1+w^2≠0)).congr_deriv
  norm_num
  field_simp [(sqrt_pos.mpr (by positivity : 0<1+w^2)).ne'] <;>ring
def u(w:ℝ)(i:I):ℝ:=if i=0 then γ w else if i=1 then w else 0
def n(w:ℝ)(i:I):ℝ:=if i=0 then w else if i=1 then γ w else 0
def sign(i:I):ℝ:=if i=0 then -1 else 1
def mink(i j:I):ℝ:=if i=j then sign i else 0
def P(w:ℝ)(i j:I):ℝ:=mink i j+u w i*u w j
def du(w d:ℝ)(i:I):ℝ:=d/γ w*n w i
theorem actual_u_norm(w:ℝ):
    (∑i:I,sign i*u w i*u w i)= -1 ∧
    (∑i:I,sign i*u w i*n w i)=0 ∧ (∑i:I,sign i*n w i*n w i)=1:=by
  norm_num [sign,u,n,Fin.sum_univ_succ]
  constructor
  · nlinarith [γsq w]
  · constructor <;>nlinarith [γsq w]
theorem actual_u_jet {w:ℝ→ℝ}{x d:ℝ}(D:HasDerivAt w d x)(i:I):
    HasDerivAt (fun t=>u (w t) i) (du (w x) d i) x:=by
  fin_cases i
  · apply ((γjet (w x)).comp x D).congr_deriv
    norm_num [du,n];ring
  · apply D.congr_deriv
    norm_num [du,n];field_simp [(γpos (w x)).ne']
  · simpa [u,du,n] using (hasDerivAt_const x (0:ℝ))
  · simpa [u,du,n] using (hasDerivAt_const x (0:ℝ))
theorem actual_projected_dx(w:ℝ)(i:I):P w i 1=γ w*n w i:=by
  fin_cases i <;>norm_num [P,mink,sign,u,n] <;>nlinarith [γsq w]
def projected(w d:ℝ)(i:I):ℝ:=∑j:I,P w i j*sign j*du w d j
theorem actual_projection(w d:ℝ)(i:I):projected w d i=du w d i:=by
  have E:=actual_u_norm w
  unfold projected P
  simp_rw [add_mul,Finset.sum_add_distrib]
  have X:(∑j:I,u w i*u w j*sign j*du w d j)=0:=by
    simp_rw [du]
    have M:∀j:I,u w i*u w j*sign j*(d/γ w*n w j)=
      u w i*(d/γ w)*(sign j*u w j*n w j):=by intro j;ring
    simp_rw [M,←Finset.mul_sum,E.2.1,mul_zero]
  rw [X,add_zero]
  fin_cases i <;>norm_num [mink,sign,Fin.sum_univ_succ] <;>ring
def σ(w d:ℝ)(i j:I):ℝ:=
    (P w i 1*projected w d j+P w j 1*projected w d i)/2-P w i j*d/3
theorem actual_σ(w d:ℝ)(i j:I):
    σ w d i j=d*(n w i*n w j-P w i j/3):=by
  unfold σ
  rw [actual_projection,actual_projection,actual_projected_dx,actual_projected_dx]
  unfold du
  field_simp [(γpos w).ne'] <;>ring
def shearSquare(w d:ℝ):ℝ:=∑i:I,∑j:I,sign i*sign j*(σ w d i j)^2
theorem actual_shearSquare(w d:ℝ):shearSquare w d=2*d^2/3:=by
  unfold shearSquare
  simp_rw [actual_σ]
  norm_num [sign,n,P,mink,u,Fin.sum_univ_succ]
  ring_nf
  rw [show γ w^4=(γ w^2)^2 by ring,γsq]
  ring
def stress(w d p η:ℝ)(i j:I):ℝ:=4*p*u w i*u w j+p*mink i j-2*η*σ w d i j
theorem actual_fluxes(w d p η:ℝ):
    stress w d p η 1 0=γ w*w*(4*p-4*η*d/3) ∧
    stress w d p η 1 1=(4*w^2+1)*p-4*η*d*(γ w)^2/3:=by
  unfold stress
  rw [actual_σ,actual_σ]
  norm_num [u,mink,sign,n,P]
  constructor
  · ring
  · have H:=γsq w
    linear_combination -(2*η*d/3)*H
#print axioms actual_u_jet
#print axioms actual_projection
#print axioms actual_σ
#print axioms actual_shearSquare
#print axioms actual_fluxes
end AdS5CFT4.Gauge.FluidShock
