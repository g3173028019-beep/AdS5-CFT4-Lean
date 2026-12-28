import AdS5CFT4.Perturbative.AdjointBoxExpansion
import Mathlib.LinearAlgebra.Trace

/-! # Removing the central color in the actual adjoint loop

The commutator matrix calculated in the preceding leaf acts on N² coordinates.
Show its fourfold loop trace is identically the restricted trace on the
complexification of su(N), not just an argument about a formal dimension.
Use the fact that each insertion *factors into* the traceless slice, and
cyclic invariance of the trace of a pair of rectangular linear maps.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointBox
open Matrix LinearMap
open scoped BigOperators
variable {N : ℕ}
abbrev V (N : ℕ) := Fin N × Fin N → ℂ

def traceVec (N : ℕ) : V N →ₗ[ℂ] ℂ where
  toFun v := ∑ i : Fin N, v (i,i)
  map_add' v w := Finset.sum_add_distrib
  map_smul' a v := by
    simp [Finset.mul_sum]

def sl (N : ℕ) := LinearMap.ker (traceVec N)

def ad (A : M N) : Module.End ℂ (V N) := (insertion A).mulVecLin

theorem trace_free_image (A : M N) (v : V N) : ad A v ∈ sl N := by
  change (∑ i : Fin N, ad A v (i,i))=0
  let X : M N := fun i j => v (i,j)
  have H (i : Fin N) : ad A v (i,i)=(A*X-X*A) i i := by
    change (insertion A).mulVec v (i,i)=_
    exact actual_insertion A X i i
  simp only [H]
  change (A*X-X*A).trace=0
  rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

def intoSl (A : M N) : V N →ₗ[ℂ] sl N :=
  (ad A).codRestrict (sl N) (trace_free_image A)

def adSl (A : M N) : Module.End ℂ (sl N) := (intoSl A).comp (sl N).subtype

def physicalLoop (A B C D : M N) : ℂ :=
  LinearMap.trace ℂ (sl N) (adSl A * adSl B * adSl C * adSl D)

theorem actual_restriction (A B C D : M N) : physicalLoop A B C D=loop A B C D := by
  let f : V N →ₗ[ℂ] sl N := (intoSl A).comp (ad B * ad C * ad D)
  have full : (sl N).subtype.comp f =
      (insertion A * insertion B * insertion C * insertion D).mulVecLin := by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
    ext v i
    rfl
  have rest : f.comp (sl N).subtype = adSl A * adSl B * adSl C * adSl D := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rfl
  rw [physicalLoop, ←rest, ←LinearMap.trace_comp_comm' f (sl N).subtype, full,
    Matrix.trace_mulVecLin_eq]
  rfl

theorem finiteN_physical_box (A B C D : M N)
    (a : A.trace=0) (b : B.trace=0) (c : C.trace=0) (d : D.trace=0) :
    physicalLoop A B C D=N*single A B C D+2*double A B C D := by
  rw [actual_restriction, actual_box_color A B C D a b c d]

#print axioms actual_restriction
#print axioms finiteN_physical_box
end AdS5CFT4.Perturbative.AdjointBox
