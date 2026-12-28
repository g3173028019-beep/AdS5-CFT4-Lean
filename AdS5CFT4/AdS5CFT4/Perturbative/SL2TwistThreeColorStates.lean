import AdS5CFT4.Perturbative.SL2TwistThreeComplete
import AdS5CFT4.Perturbative.SL2TraceJets
/-! # The measured spin-six primary eigenstates are nonzero color traces.
Expand the genuine coordinate polynomials into all three divided
scalar jets. The physical trace readout applies to arbitrary finite
color matrices. An explicit traceless rank-three matrix polynomial
with a cyclic 4,2,0 jet pattern gives nonzero traces for each of the
three independent eigenstates, including the reflection-odd state.
Thus the parity doublet is not a null trace relation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.TwistThree
open Matrix Finset Polynomial
open scoped Matrix Polynomial
def coeffLow:Fin 7→ℝ:=![-360,-1080,-2376,-2952,-2376,-1080,-360]
def coeffEven:Fin 7→ℝ:=![216,648,-3780,-8640,-3780,648,216]
def coeffOdd:Fin 7→ℝ:=![0,2,5,0,-5,-2,0]
theorem coeffLow_actual:hom6 coeffLow=low:=by
  funext a b
  rw [hom6_expand]
  unfold low combo P Q T
  simp [coeffLow]
  ring
theorem coeffEven_actual:hom6 coeffEven=excitedEven:=by
  funext a b
  rw [hom6_expand]
  unfold excitedEven combo P Q T
  simp [coeffEven]
  ring
theorem coeffOdd_actual:hom6 coeffOdd=excitedOdd:=by
  funext a b
  rw [hom6_expand]
  unfold excitedOdd T
  simp [coeffOdd]
  ring
def traceWeight (c:Fin 7→ℝ) (j:Fin 7) (r k:ℕ):ℝ:=
  c j*(Nat.choose (6-j.val) r:ℝ)*(-1:ℝ)^(6-j.val-r)*(Nat.choose j.val k:ℝ)*(-1:ℝ)^k
theorem actual_jet_expansion (c:Fin 7→ℝ) (x y z:ℝ):
    lift (hom6 c) x y z=
      ∑j:Fin 7,∑r∈range (7-j.val),∑k∈range (j.val+1),
        traceWeight c j r k*x^r*y^(6-r-k)*z^k:=by
  unfold lift hom6
  apply sum_congr rfl
  intro j _
  rw [sub_eq_add_neg x y,sub_eq_add_neg y z,add_comm y (-z),add_pow,add_pow]
  rw [show 7-j.val=6-j.val+1 by omega]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r R
  apply sum_congr rfl
  intro k K
  have R':r≤6-j.val:=by have:=mem_range.mp R;omega
  have K':k≤j.val:=by have:=mem_range.mp K;omega
  unfold traceWeight
  rw [show -y=(-1:ℝ)*y by ring,show -z=(-1:ℝ)*z by ring,mul_pow,mul_pow,
      show 6-r-k=(6-j.val-r)+(j.val-k) by omega,pow_add]
  ring
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def trace6 (c:Fin 7→ℝ) (Z:Matrix ι ι ℝ[X]):ℝ:=
  ∑j:Fin 7,∑r∈range (7-j.val),∑k∈range (j.val+1),
    traceWeight c j r k*((SL2.jet Z r*SL2.jet Z (6-r-k))*SL2.jet Z k).trace
def colorCycle:Matrix (Fin 3) (Fin 3) ℝ[X]:=!![0,X^4,0;0,0,X^2;1,0,0]
theorem actual_traceless_cycle:colorCycle.trace=0:=by norm_num [colorCycle,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three]
theorem actual_cycle_jet (r:ℕ):SL2.jet colorCycle r=
    !![0,(if r=4 then 1 else 0),0;0,0,(if r=2 then 1 else 0);
      (if r=0 then 1 else 0),0,0]:=by
  ext a b
  fin_cases a <;>fin_cases b <;>simp [SL2.jet,colorCycle,Polynomial.coeff_X_pow,eq_comm]
  change (if r=0 then (1:ℝ) else 0)=(1:ℝ[X]).coeff r
  rw [Polynomial.coeff_one]
def cycleRead (r s t:ℕ):ℝ:=
  (if r=4 then 1 else 0)*(if s=2 then 1 else 0)*(if t=0 then 1 else 0)+
  (if r=2 then 1 else 0)*(if s=0 then 1 else 0)*(if t=4 then 1 else 0)+
  (if r=0 then 1 else 0)*(if s=4 then 1 else 0)*(if t=2 then 1 else 0)
theorem actual_cycle_trace (r s t:ℕ):
    ((SL2.jet colorCycle r*SL2.jet colorCycle s)*SL2.jet colorCycle t).trace=cycleRead r s t:=by
  rw [actual_cycle_jet,actual_cycle_jet,actual_cycle_jet]
  simp [cycleRead,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three]
  by_cases R4:r=4 <;>by_cases R2:r=2 <;>by_cases R0:r=0 <;>simp [R4,R2,R0]
theorem actual_trace6_cycle (c:Fin 7→ℝ):
    trace6 c colorCycle=15*c 0-5*c 1+2*c 2-3*c 3+7*c 4-10*c 5+15*c 6:=by
  unfold trace6
  simp only [actual_cycle_trace]
  norm_num [traceWeight,cycleRead,Fin.sum_univ_succ,Finset.sum_range_succ,Nat.choose]
  ring
theorem trace_low_nonzero:trace6 coeffLow colorCycle= -7128 ∧ trace6 coeffLow colorCycle≠0:=by
  rw [actual_trace6_cycle]
  norm_num [coeffLow]
theorem trace_even_nonzero:trace6 coeffEven colorCycle= -11340 ∧ trace6 coeffEven colorCycle≠0:=by
  rw [actual_trace6_cycle]
  norm_num [coeffEven]
theorem trace_odd_nonzero:trace6 coeffOdd colorCycle= -15 ∧ trace6 coeffOdd colorCycle≠0:=by
  rw [actual_trace6_cycle]
  norm_num [coeffOdd]
end AdS5CFT4.Perturbative.SL2.TwistThree
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_jet_expansion
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.trace_low_nonzero
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.trace_even_nonzero
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.trace_odd_nonzero
