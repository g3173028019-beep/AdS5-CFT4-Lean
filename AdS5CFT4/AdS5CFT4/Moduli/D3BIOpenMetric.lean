import AdS5CFT4.Moduli.D3BIParallelHessian

/-! True open-string kinetic geometry in the parallel-field local
Lorentz frame. The field strength is extracted from the same actual
DBI matrix; the metric and its inverse are evaluated by matrix
multiplication. The Hessian is exactly Maxwell on that metric plus
the constant pseudoscalar term, not an imposed effective light cone. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld.Optics
open Real Matrix Finset
open scoped BigOperators

abbrev Mat:=Matrix (Fin 4) (Fin 4) ℝ
def eta:Mat:=diagonal ![-1,1,1,1]
def field(e b:Vec):Mat:=matrix e b-eta
def openMetric(e b:ℝ):Mat:=eta-field (axial e) (axial b)*eta*field (axial e) (axial b)
def openInverse(e b:ℝ):Mat:=diagonal ![-(A e)⁻¹,(B b)⁻¹,(B b)⁻¹,(A e)⁻¹]

theorem exact_parallel_open_metric(e b:ℝ):
    openMetric e b=diagonal ![-A e,B b,B b,A e]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [openMetric,field,eta,matrix,axial,Matrix.mul_apply,Fin.sum_univ_four,Matrix.diagonal_apply,A,B]
  <;>ring

theorem exact_open_inverse {e b:ℝ}(ep:0<A e):
    openMetric e b*openInverse e b=1 ∧ openInverse e b*openMetric e b=1:=by
  have bp:0<B b:=by unfold B;positivity
  rw [exact_parallel_open_metric]
  unfold openInverse
  constructor <;> rw [Matrix.diagonal_mul_diagonal] <;> ext i j <;> fin_cases i <;>fin_cases j <;>
    simp [Matrix.diagonal_apply,Matrix.one_apply,ep.ne',bp.ne']

theorem open_metric_determinant(e b:ℝ):
    (openMetric e b).det= -(A e)^2*(B b)^2:=by
  rw [exact_parallel_open_metric,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]
  ring

/-- All indices in the genuine antisymmetric small field are retained.
Diagonal open metric permits the explicit two-index reduction of
f_{μν} f_{αβ} G^{μα} G^{νβ}. -/
def openNorm(e b:ℝ)(p q:Vec):ℝ:=
    ∑i:Fin 4,∑j:Fin 4,openInverse e b i i*openInverse e b j j*(field p q i j)^2

theorem actual_open_norm {e b:ℝ}(ep:0<A e)(p q:Vec):
    openNorm e b p q=
      2*(perpSq q/(A e*B b)+(q 2)^2/(B b)^2-
        perpSq p/(A e*B b)-(p 2)^2/(A e)^2):=by
  unfold openNorm field openInverse eta matrix perpSq
  simp [Fin.sum_univ_four,Matrix.diagonal_apply]
  ring

def quadraticOpen(e b:ℝ)(p q:Vec):ℝ:=
    -Real.sqrt (A e*B b)*openNorm e b p q/4+e*b/Real.sqrt (A e*B b)*dot p q

theorem physical_open_hessian_coeff {e b:ℝ}(ep:0<A e)(p q:Vec):
    quadraticOpen e b p q=quadraticForm e b p q/(2*Real.sqrt (A e*B b)):=by
  have bp:0<B b:=by unfold B;positivity
  have hp:0<A e*B b:=mul_pos ep bp
  have sp:=Real.sqrt_pos.2 hp
  have S:=Real.sq_sqrt hp.le
  rw [quadraticOpen,actual_open_norm ep,quadraticForm]
  field_simp [ep.ne',bp.ne',sp.ne']
  rw [show Real.sqrt (A e*B b)^2=A e*B b from S]
  ring

theorem actual_hessian_from_metric {e b:ℝ}(ep:0<A e)(p q:Vec):
    HasDerivAt (deriv (fun s:ℝ=>lagrangian (path (axial e) p s) (path (axial b) q s)))
      (2*quadraticOpen e b p q) 0:=by
  rw [physical_open_hessian_coeff ep]
  convert actual_parallel_hessian ep p q using 1
  ring

#print axioms exact_parallel_open_metric
#print axioms exact_open_inverse
#print axioms actual_open_norm
#print axioms actual_hessian_from_metric
end AdS5CFT4.Moduli.D3BornInfeld.Optics
