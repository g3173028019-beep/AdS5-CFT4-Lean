import AdS5CFT4.Protected.IIBFirstMassiveCliffordEight
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The actual massive little-group vector-spinor is the kernel of
the Spin(9) gamma contraction on a genuine nine-vector times a
sixteen-spinor. The ninth Clifford matrix is invertible, so dropping
the ninth vector component identifies the kernel with eight actual
spinor copies, of dimension 128. This is not a formal label count. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix Finset
open AdS5CFT4.SUSY.IIBSpin (S16 M16)
open scoped Classical
abbrev I9:=Option I8
abbrev V16:=S16→ℂ
abbrev VectorSpinor:=I9→V16
abbrev TransverseSpinor:=I8→V16

def gamma9(i:I9):M16:=i.elim ninth gamma8
@[simp] lemma gamma9_none:gamma9 none=ninth:=rfl
@[simp] lemma gamma9_some(i:I8):gamma9 (some i)=gamma8 i:=rfl
theorem cliff9(i j:I9):gamma9 i*gamma9 j+gamma9 j*gamma9 i=if i=j then (2:ℂ) • (1:M16) else 0:=by
 cases i with
 | none=>cases j with
   | none=>simp [gamma9,ninth_square,two_smul]
   | some j=>simpa using ninth_anticomm j
 | some i=>cases j with
   | none=>simpa [add_comm] using ninth_anticomm i
   | some j=>simpa using cliff8 i j
theorem hermitian9all(i:I9):(gamma9 i)ᴴ=gamma9 i:=by cases i <;>simp [gamma9,hermitian9,hermitian8]

def gammaTrace:VectorSpinor→ₗ[ℂ]V16 where
 toFun ψ:=∑i:I9,gamma9 i*ᵥψ i
 map_add' a b:=by simp [Pi.add_apply,Matrix.mulVec_add,sum_add_distrib]
 map_smul' t a:=by simp [Pi.smul_apply,Matrix.mulVec_smul,Finset.smul_sum]

abbrev gammaTraceless:=LinearMap.ker gammaTrace
def sum8(v:TransverseSpinor):V16:=∑i:I8,gamma8 i*ᵥv i
def lift8(v:TransverseSpinor):VectorSpinor:=fun i=>i.elim (-(ninth*ᵥsum8 v)) v

lemma gammaTrace_read(v:VectorSpinor):
 gammaTrace v=ninth*ᵥv none+sum8 (fun i=>v (some i)):=by
 change (∑i:I9,gamma9 i*ᵥv i)=_
 rw [Fintype.sum_option]
 rfl

lemma trace_lift8(v:TransverseSpinor):gammaTrace (lift8 v)=0:=by
 rw [gammaTrace_read]
 simp only [lift8,Option.elim_none,Option.elim_some,Matrix.mulVec_neg,Matrix.mulVec_mulVec,ninth_square,Matrix.one_mulVec,neg_add_cancel]

/-- True gamma-traceless rest-frame constraint, solving one
actual spinor component rather than attributing an assumed dimension. -/
def gammaTraceEquiv:TransverseSpinor≃ₗ[ℂ]gammaTraceless where
 toFun v:=⟨lift8 v,trace_lift8 v⟩
 invFun v:=fun i=>v.val (some i)
 left_inv v:=rfl
 right_inv ψ:=by
  apply Subtype.ext
  funext i
  cases i with
  | some i=>rfl
  | none=>
    have H:gammaTrace ψ.val=0:=ψ.property
    rw [gammaTrace_read] at H
    have E:ninth*ᵥψ.val none= -sum8 (fun i=>ψ.val (some i)):=eq_neg_of_add_eq_zero_left H
    have F:=congrArg (fun w:V16=>ninth*ᵥw) E
    simp only [Matrix.mulVec_neg,Matrix.mulVec_mulVec,ninth_square,Matrix.one_mulVec] at F
    exact F.symm
 map_add' a b:=by
  apply Subtype.ext
  funext i
  cases i with
  |some i=>rfl
  |none=>simp [lift8,sum8,Pi.add_apply,Matrix.mulVec_add,sum_add_distrib] <;>abel
 map_smul' c a:=by
  apply Subtype.ext
  funext i
  cases i with
  |some i=>rfl
  |none=>simp [lift8,sum8,Pi.smul_apply,Matrix.mulVec_smul,←Finset.smul_sum,←smul_add]

theorem actual_spinor_vector_dimension:Module.finrank ℂ gammaTraceless=128:=by
 rw [←gammaTraceEquiv.finrank_eq]
 change Module.finrank ℂ (I8→S16→ℂ)=128
 rw [Module.finrank_pi_fintype]
 simp only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
 have A:Fintype.card I8=8:=by decide
 have B:Fintype.card S16=16:=by decide
 simp [A,B]

#print axioms cliff9
#print axioms gammaTraceEquiv
#print axioms actual_spinor_vector_dimension
end AdS5CFT4.Protected.IIBMassive
