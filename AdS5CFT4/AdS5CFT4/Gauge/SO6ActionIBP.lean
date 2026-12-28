import AdS5CFT4.Gauge.SO6ActionVariation
/-! Exact local integration-by-parts identities for the *summed*
five-dimensional parity-even action. Boundary divergence densities
remain explicit. No spatial integral or endpoint conditions are
inferred. This fixes the Euler rows appearing in the Noether identity.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators

theorem trace_contract(f:Ix→Ix→Mat):
    (contract f).trace=∑i:Ix,∑j:Ix,lorentz i*lorentz j*(f i j).trace:=by
  unfold contract
  simp only [Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

theorem vector_antipair(DB Q:Ix→Ix→Mat)(qa:∀i j,Q j i= -Q i j):
    contract (fun i j=>(DB i j-DB j i)*Q i j)=
      (2:ℝ)•contract (fun i j=>DB i j*Q i j):=by
  have E:contract (fun i j=>DB j i*Q i j)= -contract (fun i j=>DB i j*Q i j):=by
    calc contract (fun i j=>DB j i*Q i j)=contract (fun i j=>DB i j*Q j i):=(contract_swap _).symm
         _=contract (fun i j=> -(DB i j*Q i j)):=by congr 1;funext i j;rw [qa,mul_neg]
         _=_:=contract_neg _
  simp_rw [sub_mul]
  rw [contract_sub,E]
  module

def gaugeBoundaryD(B:Ix→Mat)(DB Q:Ix→Ix→Mat)(DQ:Ix→Ix→Ix→Mat):ℝ:=
  ((contract (fun i j=>DB i j*Q i j+B j*DQ i i j)).trace)/2

theorem actual_vector_IBP(T:Mat)(g:ℝ)(P:Ix→Mat)(F:Ix→Ix→Mat)
    (B:Ix→Mat)(DB:Ix→Ix→Mat)(DQ:Ix→Ix→Ix→Mat)
    (fa:∀i j,F j i= -F i j):
    vectorVariation g T P F B DB=
      (∑j:Ix,(B j*gaugeEuler g T P DQ j).trace)+
      gaugeBoundaryD B DB (fun i j=>displacement T (F i j)) DQ:=by
  let Q:=fun i j=>displacement T (F i j)
  have qa(i j:Ix):Q j i= -Q i j:=by unfold Q displacement;rw [fa];noncomm_ring
  let X:ℝ:=(contract (fun i j=>DB i j*Q i j)).trace
  let W:ℝ:=(contract (fun i j=>B j*DQ i i j)).trace
  let S:ℝ:=∑i:Ix,lorentz i*(g/2*(B i*scalarCurrent T (P i)).trace)
  have V: (∑i:Ix,∑j:Ix,lorentz i*lorentz j*(((DB i j-DB j i)*Q i j).trace/4))=X/2:=by
    calc _=(contract (fun i j=>(DB i j-DB j i)*Q i j)).trace/4:=by
            rw [trace_contract,Finset.sum_div]
            apply Finset.sum_congr rfl;intro i _
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl;intro j _
            rw [mul_div_assoc]
         _=X/2:=by rw [vector_antipair DB Q qa,Matrix.trace_smul];simp [X,smul_eq_mul];ring
  have S1:(∑j:Ix,(B j*((g/2)•lorentz j•scalarCurrent T (P j))).trace)=S:=by
    unfold S
    apply Finset.sum_congr rfl;intro j _
    simp [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    ring
  have E(j:Ix):(B j*((-1/2:ℝ)•∑i:Ix,(lorentz i*lorentz j)•DQ i i j)).trace=
      (-1/2)*(∑i:Ix,(lorentz i*lorentz j)*(B j*DQ i i j).trace):=by
    simp [Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sum,Matrix.trace_sum,smul_eq_mul]
  have G1:(∑j:Ix,(B j*((-1/2:ℝ)•∑i:Ix,(lorentz i*lorentz j)•DQ i i j)).trace)= -W/2:=by
    simp_rw [E]
    rw [←Finset.mul_sum,Finset.sum_comm]
    unfold W
    rw [trace_contract]
    ring
  have G:(∑j:Ix,(B j*gaugeEuler g T P DQ j).trace)=S-W/2:=by
    unfold gaugeEuler
    simp_rw [Matrix.mul_add,Matrix.trace_add,Finset.sum_add_distrib]
    rw [G1,S1]
    ring
  have BD:gaugeBoundaryD B DB Q DQ=(X+W)/2:=by
    unfold gaugeBoundaryD X W
    unfold contract
    simp_rw [smul_add,Finset.sum_add_distrib,Matrix.trace_add]
  change S+(∑i:Ix,∑j:Ix,lorentz i*lorentz j*(((DB i j-DB j i)*Q i j).trace/4))=
    (∑j:Ix,(B j*gaugeEuler g T P DQ j).trace)+gaugeBoundaryD B DB Q DQ
  rw [V,G,BD]
  ring

theorem actual_scalar_IBP_full(g:ℝ)(T H:Mat)(P DP DH:Ix→Mat)(F:Ix→Ix→Mat):
    scalarVariation g T H P DH F=
      (H*scalarEuler g T P DP F).trace+
      ∑i:Ix,lorentz i*scalarBoundaryDerivative T⁻¹ (P i) (DP i) H (DH i):=by
  let S:Mat:=T⁻¹
  have A:(∑i:Ix,lorentz i*((H*S*P i*S*P i*S).trace/2-(DH i*S*P i*S).trace/2))=
      (H*(∑i:Ix,lorentz i•scalarRow S (P i) (DP i))).trace+
      ∑i:Ix,lorentz i*scalarBoundaryDerivative S (P i) (DP i) H (DH i):=by
    have E(i:Ix):(H*S*P i*S*P i*S).trace/2-(DH i*S*P i*S).trace/2=
        (H*scalarRow S (P i) (DP i)).trace+scalarBoundaryDerivative S (P i) (DP i) H (DH i):=
      actual_scalar_IBP S (P i) (DP i) H (DH i)
    simp_rw [E,mul_add,Finset.sum_add_distrib]
    simp [Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have B:(∑i:Ix,∑j:Ix,lorentz i*lorentz j*(-(H*S*F i j*S*F i j*S).trace/4))=
      (H*(∑i:Ix,∑j:Ix,(lorentz i*lorentz j)•gaugeScalarRow S (F i j))).trace:=by
    simp only [Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    simp only [gaugeScalarRow,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc]
    ring
  have C: -g^2*(H*((2:ℝ)•T-T.trace•(1:Mat))).trace=(H*potentialRow g T).trace:=by
    simp [potentialRow,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  unfold scalarVariation
  change _+_-_=_
  rw [A,B]
  have D:g^2*(H*((2:ℝ)•T-T.trace•(1:Mat))).trace= -(H*potentialRow g T).trace:=by linarith only [C]
  rw [D]
  unfold scalarEuler
  simp only [Matrix.mul_add,Matrix.trace_add]
  ring

#print axioms vector_antipair
#print axioms actual_vector_IBP
#print axioms actual_scalar_IBP_full
end AdS5CFT4.Gauge.SO6
