import AdS5CFT4.Gauge.TwistedIRVectorForms
/-! The selected external Cartan perturbation has no linear scalar
or metric stress source about the purely internal magnetic
background. This is checked from the literal contractions, and
limits the fixed-product metric Maxwell-CS analysis to linear order. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
open Matrix Real
open scoped BigOperators
def normSq(L r y u v B:ℝ):ℝ:=
  ∑i:Ix,∑j:Ix,field u v B i j*raised L r y u v B i j
def contract(L r y u v B:ℝ)(i j:Ix):ℝ:=
    ∑k:Ix,∑l:Ix,field u v B i k*invMetric (areaScale L) (A0 L) U0 r y k l*field u v B j l
def stress(L r y u v B:ℝ)(i j:Ix):ℝ:=
    (contract L r y u v B i j-metric (areaScale L) (A0 L) U0 r y i j*normSq L r y u v B/6)/2
theorem actual_contract_diagonal(L r y u v B:ℝ)(i j:Ix):
    contract L r y u v B i j=∑k:Ix,field u v B i k*diagInv (areaScale L) (A0 L) U0 r y k*field u v B j k:=by
  unfold contract
  simp_rw [inv_diagonal (areaScale L) (A0 L) U0 r y,mul_ite,ite_mul,mul_zero,zero_mul]
  simp
theorem actual_contract_scaling(L r y u v B ε:ℝ)(i j:Ix):
    contract L r y (ε*u) (ε*v) B i j=
      ε^2*contract L r y u v 0 i j+contract L r y 0 0 B i j:=by
  simp_rw [actual_contract_diagonal]
  rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,field,eps] <;>ring
theorem actual_norm_scaling(L r y u v B ε:ℝ):
    normSq L r y (ε*u) (ε*v) B=
      ε^2*normSq L r y u v 0+normSq L r y 0 0 B:=by
  unfold normSq
  simp_rw [actual_raised]
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,field,eps]
  ring
theorem actual_stress_scaling(L r y u v B ε:ℝ)(i j:Ix):
    stress L r y (ε*u) (ε*v) B i j=
      ε^2*stress L r y u v 0 i j+stress L r y 0 0 B i j:=by
  unfold stress
  rw [actual_contract_scaling,actual_norm_scaling]
  ring
theorem actual_no_linear_source(L r y u v B:ℝ)(i j:Ix):
    HasDerivAt (fun ε=>stress L r y (ε*u) (ε*v) B i j) 0 0∧
    HasDerivAt (fun ε=>normSq L r y (ε*u) (ε*v) B) 0 0:=by
  have A:(fun ε:ℝ=>stress L r y (ε*u) (ε*v) B i j)=fun ε=>
      ε^2*stress L r y u v 0 i j+stress L r y 0 0 B i j:=funext (fun ε=>actual_stress_scaling L r y u v B ε i j)
  have C:(fun ε:ℝ=>normSq L r y (ε*u) (ε*v) B)=fun ε=>
      ε^2*normSq L r y u v 0+normSq L r y 0 0 B:=funext (actual_norm_scaling L r y u v B)
  rw [A,C]
  constructor
  · simpa using ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (stress L r y u v 0 i j)).add_const (stress L r y 0 0 B i j))
  · simpa using ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (normSq L r y u v 0)).add_const (normSq L r y 0 0 B))
#print axioms actual_contract_scaling
#print axioms actual_norm_scaling
#print axioms actual_no_linear_source
end AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
