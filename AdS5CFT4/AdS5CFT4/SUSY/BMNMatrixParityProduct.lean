import AdS5CFT4.SUSY.BMNMatrixPolynomialRing
/-! The grading automorphism respects the actual convolution
polynomial product; Q annihilates the scalar coefficient
algebra and parity fixes it. These facts are used on the
genuine matrix and multitrace generated algebras. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset Matrix
open scoped Classical BigOperators

lemma parity_prod (N:ℕ) (a b:A N):
    BMNGeneric.parity (BMNGeneric.prod a b)=BMNGeneric.prod (BMNGeneric.parity a) (BMNGeneric.parity b):=by
  induction a using Finsupp.induction_linear with
  | zero=>simp [BMNGeneric.prod_zero_left]
  | add a z ha hz=>simp only [BMNGeneric.prod_add_left,map_add,ha,hz]
  | single m e=>
    induction b using Finsupp.induction_linear with
    | zero=>simp [BMNGeneric.prod_zero_right]
    | add b z hb hz=>simp only [BMNGeneric.prod_add_right,map_add,hb,hz]
    | single n z=>
      rw [BMNGeneric.prod_single,BMNGeneric.parity_read,map_mul,BMNGeneric.parity_read,
        BMNGeneric.parity_read,BMNGeneric.prod_single]

theorem polyParity_mul (N:ℕ) (a b:Poly N):
    polyParity N (a*b)=polyParity N a*polyParity N b := by
  ext t
  exact congrArg (fun x:A N=>x t) (parity_prod N a.coeff b.coeff)
theorem matParity_mul (N:ℕ) (X Y:PMat N):
    matParity N (X*Y)=matParity N X*matParity N Y:=by
  ext i j
  simp only [matParity_entry,Matrix.mul_apply,map_sum,polyParity_mul]

lemma polyQ_scalar (N:ℕ) (r:R N):polyQ N (algebraMap (R N) (Poly N) r)=0:=by
  change (⟨Q N (Finsupp.single 0 (algebraMap (R N) (E N) r))⟩:Poly N)=0
  rw [Q,BMNGeneric.Q_read]
  simp [BMNGeneric.K,CliffordAlgebra.contractLeft_algebraMap]
lemma polyParity_scalar (N:ℕ) (r:R N):polyParity N (algebraMap (R N) (Poly N) r)=algebraMap (R N) (Poly N) r:=by
  change (⟨BMNGeneric.parity (Finsupp.single 0 (algebraMap (R N) (E N) r))⟩:Poly N)=_
  rw [BMNGeneric.parity_read,BMNGeneric.parityE.commutes]
  rfl

theorem matQ_scalar (N:ℕ) (r:R N):matQ N (algebraMap (R N) (PMat N) r)=0 := by
  apply Matrix.ext
  intro i j
  simp only [matQ_entry,Matrix.algebraMap_matrix_apply,Matrix.zero_apply]
  by_cases H:i=j
  · rw [if_pos H,polyQ_scalar]
  · rw [if_neg H,map_zero]
theorem matParity_scalar (N:ℕ) (r:R N):
    matParity N (algebraMap (R N) (PMat N) r)=algebraMap (R N) (PMat N) r:=by
  apply Matrix.ext
  intro i j
  simp only [matParity_entry,Matrix.algebraMap_matrix_apply]
  by_cases H:i=j
  · rw [if_pos H,polyParity_scalar]
  · rw [if_neg H,map_zero]

theorem parity_trace (N:ℕ) (X:PMat N):polyParity N (trace X)=trace (matParity N X):=by
  simp [trace,Matrix.diag,map_sum]

#print axioms polyParity_mul
#print axioms matQ_scalar
#print axioms matParity_mul
#print axioms parity_trace
end AdS5CFT4.SUSY.BMNMatrix
