import AdS5CFT4.SUSY.BMNMatrixSourceRead
import AdS5CFT4.SUSY.BMNGenericLeibniz
/-! The actual convolution algebra carries Q and parity as
linear maps and obeys the signed product rule. Promote these
maps to literal matrices to analyze the genuine trace-word
sector of the classical BMN complex. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset Matrix
open scoped Classical BigOperators
abbrev Poly (N:ℕ):=BMNGeneric.Poly (R N) (Ix N) (Odd N)
abbrev PMat (N:ℕ):=Matrix (Fin N) (Fin N) (Poly N)

def polyQ (N:ℕ):Poly N→ₗ[R N]Poly N where
  toFun a:=⟨Q N a.coeff⟩
  map_add' a b:=by ext t; exact congrArg (fun x:A N=>x t) (map_add (Q N) a.coeff b.coeff)
  map_smul' r a:=by ext t; exact congrArg (fun x:A N=>x t) (map_smul (Q N) r a.coeff)
def polyParity (N:ℕ):Poly N→ₗ[R N]Poly N where
  toFun a:=⟨BMNGeneric.parity a.coeff⟩
  map_add' a b:=by ext t; exact congrArg (fun x:A N=>x t) (map_add (BMNGeneric.parity) a.coeff b.coeff)
  map_smul' r a:=by ext t; exact congrArg (fun x:A N=>x t) (map_smul (BMNGeneric.parity) r a.coeff)

theorem poly_Q_prod (N:ℕ) (a b:Poly N):
    polyQ N (a*b)=polyQ N a*b+polyParity N a*polyQ N b:=by
  ext t
  exact congrArg (fun x:A N=>x t) (BMNGeneric.signed_Leibniz (qcov N) (fvec N) a.coeff b.coeff)

def matLinear {N:ℕ} (F:Poly N→ₗ[R N]Poly N):PMat N→ₗ[R N]PMat N where
  toFun X:=fun i j=>F (X i j)
  map_add' X Y:=by apply Matrix.ext;intro i j;exact map_add F (X i j) (Y i j)
  map_smul' r X:=by apply Matrix.ext;intro i j;exact map_smul F r (X i j)

def matQ (N:ℕ):PMat N→ₗ[R N]PMat N:=matLinear (polyQ N)
def matParity (N:ℕ):PMat N→ₗ[R N]PMat N:=matLinear (polyParity N)

@[simp] lemma matQ_entry (N:ℕ) (X:PMat N) (i j:Fin N):matQ N X i j=polyQ N (X i j):=rfl
@[simp] lemma matParity_entry (N:ℕ) (X:PMat N) (i j:Fin N):matParity N X i j=polyParity N (X i j):=rfl

theorem mat_Q_prod (N:ℕ) (X Y:PMat N):
    matQ N (X*Y)=matQ N X*Y+matParity N X*matQ N Y:=by
  ext i j
  simp only [matQ_entry,Matrix.mul_apply,map_sum,poly_Q_prod,Matrix.add_apply,
    matParity_entry,sum_add_distrib]

theorem Q_trace (N:ℕ) (X:PMat N):polyQ N (trace X)=trace (matQ N X):=by
  simp [trace,Matrix.diag,map_sum]

#print axioms poly_Q_prod
#print axioms mat_Q_prod
#print axioms Q_trace
end AdS5CFT4.SUSY.BMNMatrix
