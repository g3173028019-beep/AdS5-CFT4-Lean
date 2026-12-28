import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Complex.Basic
/-! Algebraic diagonal projection on an unrestricted finite-support
basis, not a finite occupancy cutoff. Any linear operator preserving
a measured diagonal charge also preserves each selected eigenspace
and its actual coefficientwise projection. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {I : Type*}
def diagOp (b : Module.Basis I ℂ M) (d : I→ℂ) : Module.End ℂ M :=
  b.constr ℂ (fun i => d i • b i)

@[simp] theorem diag_basis (b : Module.Basis I ℂ M) (d : I→ℂ) (i : I) :
  diagOp b d (b i)=d i • b i := by rw [diagOp,Module.Basis.constr_basis]

lemma diag_coord (b : Module.Basis I ℂ M) (d : I→ℂ) (j : I) (v : M) :
    b.repr (diagOp b d v) j=d j*b.repr v j := by
  have H : (b.coord j).comp (diagOp b d) = d j • b.coord j := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply,diag_basis,map_smul,LinearMap.smul_apply,smul_eq_mul]
    change d i * b.repr (b i) j = d j * b.repr (b i) j
    rw [Module.Basis.repr_self,Finsupp.single_apply]
    by_cases h:j=i <;> simp [h]
  exact congrArg (fun L : M→ₗ[ℂ] ℂ=>L v) H

theorem diag_eq (b : Module.Basis I ℂ M) (D : Module.End ℂ M) (d : I→ℂ)
  (h : ∀ i,D (b i)=d i • b i) : D=diagOp b d := by
  apply b.ext
  intro i
  rw [h,diag_basis]

theorem filter_commutes (b : Module.Basis I ℂ M) (d : I→ℂ) (f : ℂ→ℂ)
    (X : Module.End ℂ M) (h : diagOp b d * X = X * diagOp b d) :
    diagOp b (f∘d) * X = X * diagOp b (f∘d) := by
  apply b.ext
  intro i
  apply b.repr.injective
  ext j
  change b.repr (diagOp b (f∘d) (X (b i))) j =
    b.repr (X (diagOp b (f∘d) (b i))) j
  rw [diag_coord,diag_basis,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]
  have H := congrArg (fun L : Module.End ℂ M => b.repr (L (b i)) j) h
  change b.repr (diagOp b d (X (b i))) j=b.repr (X (diagOp b d (b i))) j at H
  rw [diag_coord,diag_basis,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul] at H
  by_cases hc:d i=d j
  · simp [Function.comp_def,hc]
  · have z : b.repr (X (b i)) j=0 := by
      have E : (d j-d i)*b.repr (X (b i)) j=0 := by rw [sub_mul,H,sub_self]
      exact (mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr (Ne.symm hc))
    simp [z]

#print axioms filter_commutes
end AdS5CFT4.SUSY.HarmonicPair
