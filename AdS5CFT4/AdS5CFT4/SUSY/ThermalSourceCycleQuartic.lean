import AdS5CFT4.SUSY.ThermalSourceCycleObstruction
/-! Actual finite matrix traces distinguishing the hidden 4-cycle phase.
For ANY diagonal propagation factors the pair and triple traces agree.
At four equal positive thermal separations the original weighted fourth
matrix power measures a strictly different loop product, with exact
Boltzmann and partition normalization. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalSourceTomography.Cycle
open Matrix Complex BigOperators NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate

abbrev Mat:=Matrix (Fin 4) (Fin 4) ℂ
def weighted(r:Fin 4→ℂ)(M:Mat):Mat:=diagonal r*M

lemma actual_weighted_entry(r:Fin 4→ℂ)(M:Mat)(i j:Fin 4):
    weighted r M i j=r i*M i j:=by rw [weighted,Matrix.diagonal_mul]

lemma pair_product_same(i j:Fin 4):A i j*A j i=B i j*B j i:=by
  fin_cases i <;> fin_cases j <;> norm_num [A,B]

theorem literal_pair_trace_same(r s:Fin 4→ℂ):
    Matrix.trace (weighted r A*weighted s A)=Matrix.trace (weighted r B*weighted s B):=by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [actual_weighted_entry]
  calc
    _=r i*s j*(A i j*A j i):=by ring
    _=_:=by rw [pair_product_same];ring

theorem literal_triple_trace_same(r s t:Fin 4→ℂ):
    Matrix.trace (weighted r A*weighted s A*weighted t A)=
    Matrix.trace (weighted r B*weighted s B*weighted t B):=by
  rw [ThermalTriple.trace_three,ThermalTriple.trace_three]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [actual_weighted_entry]
  calc
    _=r i*s j*t k*(A i j*A j k*A k i):=by ring
    _=0:=by rw [actual_triangle_A,mul_zero]
    _=r i*s j*t k*(B i j*B j k*B k i):=by rw [actual_triangle_B,mul_zero]
    _=_:=by ring

def squareA(r:Fin 4→ℂ):Mat:=
  !![r 0*(r 1+r 3),0,r 0*(r 1+r 3),0;
    0,r 1*(r 0+r 2),0,r 1*(r 0+r 2);
    r 2*(r 1+r 3),0,r 2*(r 1+r 3),0;
    0,r 3*(r 0+r 2),0,r 3*(r 0+r 2)]
def squareB(r:Fin 4→ℂ):Mat:=
  !![r 0*(r 1+r 3),0,r 0*(r 1-r 3),0;
    0,r 1*(r 0+r 2),0,r 1*(-r 0+r 2);
    r 2*(r 1-r 3),0,r 2*(r 1+r 3),0;
    0,r 3*(-r 0+r 2),0,r 3*(r 0+r 2)]

lemma actual_squareA(r:Fin 4→ℂ):weighted r A*weighted r A=squareA r:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,actual_weighted_entry,A,squareA,Fin.sum_univ_succ] <;> ring

lemma actual_squareB(r:Fin 4→ℂ):weighted r B*weighted r B=squareB r:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,actual_weighted_entry,B,squareB,Fin.sum_univ_succ] <;> ring

theorem literal_fourth_trace_difference(r:Fin 4→ℂ):
    Matrix.trace ((weighted r A)^4)-Matrix.trace ((weighted r B)^4)=16*r 0*r 1*r 2*r 3:=by
  have X:(weighted r A)^4=squareA r*squareA r:=by rw [←actual_squareA];noncomm_ring
  have Y:(weighted r B)^4=squareB r*squareB r:=by rw [←actual_squareB];noncomm_ring
  rw [X,Y]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,squareA,squareB,Fin.sum_univ_succ]
  ring

def energyMatrix:Mat:=diagonal (fun i=>(E i:ℂ))

lemma actual_thermal_matrix(β:ℝ):
    exp ((-β/4:ℝ) • energyMatrix)=diagonal (fun i=>(Real.exp (-β*E i/4):ℂ)):=by
  have X:(-β/4:ℝ) • energyMatrix=diagonal (fun i=>((-β*E i/4:ℝ):ℂ)):=by
    ext i j
    by_cases H:i=j
    · subst j;simp [energyMatrix,Complex.real_smul];push_cast;ring
    · simp [energyMatrix,Matrix.diagonal_apply,H]
  rw [X,Matrix.exp_diagonal]
  simp only [Pi.exp_def,←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]

def partition(β:ℝ):ℝ:=∑i:Fin 4,Real.exp (-β*E i)
lemma partition_pos(β:ℝ):0<partition β:=by unfold partition;positivity

def fourth(β:ℝ)(M:Mat):ℂ:=
  Matrix.trace ((exp ((-β/4:ℝ) • energyMatrix)*M)^4)/(partition β:ℂ)

theorem actual_thermal_fourth_difference(β:ℝ):
    fourth β A-fourth β B=(16*Real.exp (-15*β/4)/partition β:ℝ):=by
  unfold fourth
  rw [actual_thermal_matrix,←sub_div]
  change (Matrix.trace ((weighted (fun i=>(Real.exp (-β*E i/4):ℂ)) A)^4)-
    Matrix.trace ((weighted (fun i=>(Real.exp (-β*E i/4):ℂ)) B)^4))/(partition β:ℂ)=_
  rw [literal_fourth_trace_difference]
  have X:Real.exp (-β*E 0/4)*Real.exp (-β*E 1/4)*Real.exp (-β*E 2/4)*Real.exp (-β*E 3/4)=
      Real.exp (-15*β/4):=by
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1
    simp [E,Eint]
    ring
  have Y:(Real.exp (-β*E 0/4):ℂ)*(Real.exp (-β*E 1/4):ℂ)*
    (Real.exp (-β*E 2/4):ℂ)*(Real.exp (-β*E 3/4):ℂ)=(Real.exp (-15*β/4):ℂ):=by
    exact_mod_cast X
  calc
    _=16*((Real.exp (-β*E 0/4):ℂ)*(Real.exp (-β*E 1/4):ℂ)*
      (Real.exp (-β*E 2/4):ℂ)*(Real.exp (-β*E 3/4):ℂ))/(partition β:ℂ):=by ring
    _=_:=by rw [Y];push_cast;ring

theorem actual_distinct_thermal_fourth(β:ℝ):fourth β A≠fourth β B:=by
  intro H
  have E:=actual_thermal_fourth_difference β
  rw [H,sub_self] at E
  have P:0<16*Real.exp (-15*β/4)/partition β:=by positivity [partition_pos β]
  exact (by exact_mod_cast P.ne':((16*Real.exp (-15*β/4)/partition β:ℝ):ℂ)≠0) E.symm

#print axioms literal_pair_trace_same
#print axioms literal_triple_trace_same
#print axioms actual_thermal_fourth_difference
#print axioms actual_distinct_thermal_fourth
end AdS5CFT4.SUSY.ThermalSourceTomography.Cycle
