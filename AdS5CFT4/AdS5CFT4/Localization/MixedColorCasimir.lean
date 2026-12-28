import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
/-! # Actual adjoint-color Casimir in the one-loop 22pp contraction
Use the matrix-unit basis and its true dual for 2 Tr(A B), instead
of assuming an abstract structure-constant Casimir or sampling SU(N).
The center commutator vanishes, and the traceless result is C_A=N.
-/
noncomputable section
open Complex Matrix Finset
namespace AdS5CFT4.Localization.MixedColor

abbrev M(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev UnitIndex(N:ℕ):=Fin N×Fin N

def E{N:ℕ}(a b:Fin N):M N:=Matrix.single a b 1
def unit{N:ℕ}(g:UnitIndex N):M N:=E g.1 g.2
def dual{N:ℕ}(g:UnitIndex N):UnitIndex N:=(g.2,g.1)
def dualEquiv(N:ℕ):Equiv.Perm (UnitIndex N):=Equiv.prodComm _ _
def br{N:ℕ}(A B:M N):M N:=A*B-B*A
theorem dual_involutive{N:ℕ}(g:UnitIndex N):dual (dual g)=g:=by cases g;rfl

theorem single_sandwich{N:ℕ}(X:M N)(a b i j:Fin N):
    (E a b*X*E b a) i j=if i=a ∧ j=a then X b b else 0:=by
  change ((Matrix.single a b (1:ℂ)*X*Matrix.single b a 1):M N) i j=_
  rw [Matrix.single_mul_mul_single,one_mul,mul_one]
  by_cases I:i=a <;> by_cases J:j=a
  · simp [Matrix.single,I,J]
  · simp [Matrix.single,I,J,Ne.symm J]
  · simp [Matrix.single,I,J,Ne.symm I]
  · simp [Matrix.single,I,J,Ne.symm I,Ne.symm J]

theorem sandwich{N:ℕ}(X:M N):
    (∑g:UnitIndex N,unit g*X*unit (dual g))=X.trace • (1:M N):=by
  ext i j
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,unit,dual,single_sandwich,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases I:i=j
  · subst j
    simp only [and_self_iff]
    have H(a:Fin N):(∑b:Fin N,if i=a then X b b else 0)=if i=a then X.trace else 0:=by
      by_cases J:i=a <;> simp [J,Matrix.trace,Matrix.diag]
    simp_rw [H]
    simp
  · have H(a:Fin N):¬(i=a ∧ j=a):=by intro h;exact I (h.1.trans h.2.symm)
    simp [H,I]

theorem sandwich_reverse{N:ℕ}(X:M N):
    (∑g:UnitIndex N,unit (dual g)*X*unit g)=X.trace • (1:M N):=by
  rw [←sandwich X]
  exact Equiv.sum_comp (dualEquiv N) (fun g↦unit g*X*unit (dual g))

theorem unit_product{N:ℕ}:
    (∑g:UnitIndex N,unit g*unit (dual g))=(N:ℂ) • (1:M N):=by
  simpa using sandwich (1:M N)

theorem unit_product_reverse{N:ℕ}:
    (∑g:UnitIndex N,unit (dual g)*unit g)=(N:ℂ) • (1:M N):=by
  simpa using sandwich_reverse (1:M N)

theorem actual_double_commutator{N:ℕ}(X:M N):
    (∑g:UnitIndex N,br (unit g) (br (unit (dual g)) X))=
      (2*(N:ℂ)) • X-(2*X.trace) • (1:M N):=by
  have F(g:UnitIndex N):br (unit g) (br (unit (dual g)) X)=
      (unit g*unit (dual g))*X-unit g*X*unit (dual g)-
      unit (dual g)*X*unit g+X*(unit (dual g)*unit g):=by
    unfold br
    noncomm_ring
  simp_rw [F,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum]
  rw [unit_product,unit_product_reverse,sandwich,sandwich_reverse]
  simp only [smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,mul_smul]
  module

theorem actual_reversed_double{N:ℕ}(X:M N):
    (∑g:UnitIndex N,br (unit (dual g)) (br (unit g) X))=
      (2*(N:ℂ)) • X-(2*X.trace) • (1:M N):=by
  rw [←actual_double_commutator X]
  exact Equiv.sum_comp (dualEquiv N) (fun g↦br (unit g) (br (unit (dual g)) X))

theorem physical_adjoint_Casimir{N:ℕ}(X:M N)(H:X.trace=0):
    (1/2:ℂ) • (∑g:UnitIndex N,br (unit g) (br (unit (dual g)) X))=(N:ℂ) • X:=by
  rw [actual_double_commutator,H,mul_zero,zero_smul,sub_zero,smul_smul]
  congr 1 <;> ring

theorem trace_unit{N:ℕ}(X:M N)(g:UnitIndex N):(X*unit g).trace=X g.2 g.1:=by
  unfold Matrix.trace Matrix.diag unit E
  rw [sum_eq_single g.2]
  · simp
  · intro i _ I
    exact Matrix.mul_single_apply_of_ne 1 g.1 g.2 i i I X
  · simp

/-- This is the covariant contraction for the actual nondegenerate
bilinear color metric 2 Tr, whose dual to E_ab is E_ba/2. -/
theorem true_metric_dual{N:ℕ}(A B:M N):
    (1/2:ℂ)*(∑g:UnitIndex N, (2*(A*unit g).trace)*(2*(B*unit (dual g)).trace))=
      2*(A*B).trace:=by
  simp_rw [trace_unit]
  simp only [dual,Fintype.sum_prod_type,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  rw [Finset.sum_comm]
  have H(a b:Fin N):2*A a b*(2*B b a)=4*(A a b*B b a):=by ring
  simp_rw [H,←mul_sum]
  ring

#print axioms actual_double_commutator
#print axioms physical_adjoint_Casimir
#print axioms true_metric_dual
end AdS5CFT4.Localization.MixedColor
