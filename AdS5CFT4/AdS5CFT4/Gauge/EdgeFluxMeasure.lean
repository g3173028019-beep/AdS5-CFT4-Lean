import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! The original finite-patch total-flux constraint. For N=n+1
equal-area patches, the allowed integral fluxes are the lattice
sum_i E_i=0, with primitive basis e_{j+1}-e_0. Its actual Gram
determinant N produces the N^{-1/2} measure factor, essential for
the constant-mode removal in the continuum edge coefficient.
The continuum use of the lattice density is the usual compact
U(1) flux-measure input (Donnelly--Wall 1412.1895 Eq8). -/
noncomputable section
namespace AdS5CFT4.Gauge.EdgeFlux
open Matrix Finset Real
open scoped BigOperators

def basis(n:ℕ):Matrix (Fin (n+1)) (Fin n) ℝ:=fun i j=>
  Fin.cases (-1) (fun k=>if k=j then 1 else 0) i
theorem actual_constraint(n:ℕ)(j:Fin n):∑i,basis n i j=0:=by
  rw [Fin.sum_univ_succ]
  simp [basis]
theorem actual_full_zero_sum {n:ℕ}(v:Fin (n+1)→ℝ)(h:∑i,v i=0):
    basis n *ᵥ (fun j=>v j.succ)=v:=by
  ext i
  rw [mulVec, dotProduct]
  refine Fin.cases ?_ ?_ i
  · have H:=h
    rw [Fin.sum_univ_succ] at H
    simp [basis]
    linarith
  · intro j
    simp [basis,ite_mul]

def gram(n:ℕ):Matrix (Fin n) (Fin n) ℝ:=(basis n)ᵀ*basis n
theorem actual_gram(n:ℕ):
    gram n=1+replicateCol Unit (fun _ : Fin n=>(1:ℝ))*replicateRow Unit (fun _ : Fin n=>(1:ℝ)):=by
  ext i j
  rw [gram,Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [transpose_apply,basis,Fin.cases_zero,Fin.cases_succ]
  by_cases E:i=j
  · subst j
    simp [Matrix.one_apply,Matrix.mul_apply,replicateCol,replicateRow,ite_mul]
  · simp [Matrix.one_apply,Matrix.mul_apply,replicateCol,replicateRow,E,Ne.symm E,ite_mul]

theorem actual_gram_det(n:ℕ):(gram n).det=(n:ℝ)+1:=by
  rw [actual_gram,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,add_comm]
def covolume(n:ℕ):ℝ:=sqrt ((gram n).det)
theorem actual_covolume(n:ℕ):covolume n=sqrt ((n:ℝ)+1):=by
  rw [covolume,actual_gram_det]
def measureFactor(n:ℕ):ℝ:=(covolume n)⁻¹
theorem density_ratio {n m:ℕ}{R S:ℝ}(hR:0<R)(hS:0<S)
    (fixedPatch:((n:ℝ)+1)*S^2=((m:ℝ)+1)*R^2):
    measureFactor n/measureFactor m=S/R:=by
  have N:0<(n:ℝ)+1:=by positivity
  have M:0<(m:ℝ)+1:=by positivity
  rw [measureFactor,measureFactor,actual_covolume,actual_covolume]
  have E:sqrt ((n:ℝ)+1)*S=sqrt ((m:ℝ)+1)*R:=by
    have EQ:(sqrt ((n:ℝ)+1)*S)^2=(sqrt ((m:ℝ)+1)*R)^2:=by
      rw [mul_pow,mul_pow,sq_sqrt N.le,sq_sqrt M.le,fixedPatch]
    have A:0<sqrt ((n:ℝ)+1)*S:=by positivity
    have B:0<sqrt ((m:ℝ)+1)*R:=by positivity
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp EQ).resolve_right (by linarith)
  field_simp [sqrt_ne_zero'.mpr N,sqrt_ne_zero'.mpr M,hR.ne']
  linear_combination -E
#print axioms actual_constraint
#print axioms actual_full_zero_sum
#print axioms actual_gram_det
#print axioms density_ratio
end AdS5CFT4.Gauge.EdgeFlux
