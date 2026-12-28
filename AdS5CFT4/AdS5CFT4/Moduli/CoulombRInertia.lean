import AdS5CFT4.Moduli.CoulombRRotation
import AdS5CFT4.Moduli.VectorHiggs

/-! The actual finite-color scalar kinetic trace evaluated on an
infinitesimal internal rotation of the diagonal Coulomb vacuum.
The null inertia directions are exactly generators that kill all
joint eigenvalue vectors, not merely a formal positive Gram ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombR
open Matrix Finset
open scoped BigOperators

def tangent {N:ℕ}(A:RGen)(x:Positions N):Scalars N:=diagonalScalars (action A x)
def contraction {N:ℕ}(u v:Positions N):ℝ:=∑a,∑I,u a I*v a I
def inertia {N:ℕ}(g:ℝ)(x:Positions N)(A B:RGen):ℝ:=
  contraction (action A x) (action B x)/g^2

theorem actual_tangent {N:ℕ}(A:RGen)(x:Positions N)(I:Fin 6)(a b:Fin N):
    HasDerivAt (fun t:ℝ=>rotatedVacuum A x t I a b) (tangent A x I a b) 0:=by
  by_cases h:a=b
  · subst b
    simpa [rotatedVacuum,tangent,diagonalScalars] using
      (rotation_position_jet A x a I).ofReal_comp
  · simpa [rotatedVacuum,tangent,diagonalScalars,Matrix.diagonal_apply_ne _ h] using
      (hasDerivAt_const (0:ℝ) (0:ℂ))

theorem diagonal_cross_trace {N:ℕ}(u v:Positions N)(I:Fin 6):
    (((diagonalScalars u I)ᴴ*(diagonalScalars v I)).trace).re=∑a,u a I*v a I:=by
  rw [(diagonalScalars_hermitian u I).eq]
  simp [diagonalScalars,Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal,Complex.mul_re]

theorem actual_contraction {N:ℕ}(x:Positions N)(A B:RGen)(g:ℝ):
    ((∑ I,(((tangent A x I)ᴴ*(tangent B x I)).trace).re)/g^2)=inertia g x A B:=by
  unfold tangent inertia contraction
  simp_rw [diagonal_cross_trace]
  rw [Finset.sum_comm]

theorem inertia_nonneg {N:ℕ}(g:ℝ)(x:Positions N)(A:RGen):
    0 ≤ inertia g x A A:=by
  unfold inertia contraction
  apply div_nonneg _ (sq_nonneg _)
  exact sum_nonneg fun a _=>sum_nonneg fun i _=>mul_self_nonneg _

theorem inertia_kernel {N:ℕ}{g:ℝ}(hg:g≠0)(x:Positions N)(A:RGen):
    inertia g x A A=0 ↔ ∀a,action A x a=0:=by
  unfold inertia contraction
  rw [div_eq_zero_iff,or_iff_left (pow_ne_zero 2 hg)]
  constructor
  · intro H a
    ext I
    have H1:= (sum_eq_zero_iff_of_nonneg
      (fun a (_:a∈univ)=>sum_nonneg fun i _=>mul_self_nonneg (action A x a i))).mp H a (mem_univ _)
    have H2:action A x a I * action A x a I=0:=
      (sum_eq_zero_iff_of_nonneg (fun i (_:i∈univ)=>mul_self_nonneg (action A x a i))).mp H1 I (mem_univ _)
    rcases mul_eq_zero.mp H2 with h|h <;>exact h
  · intro H
    simp [H]

theorem R_tangent_mod_color {N:ℕ}(A:RGen)(x:Positions N)(K:Color N)
    (h:∀I,tangent A x I=gaugeVariation x K I):
    ∀a,action A x a=0:=by
  intro a
  ext I
  have H:=congrArg (fun M:Color N=>M a a) (h I)
  have E:gaugeVariation x K I a a=0:=by
    simp [gaugeVariation,bracket,diagonalScalars,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
  rw [E] at H
  simpa [tangent,diagonalScalars] using congrArg Complex.re H

theorem inertia_symmetric {N:ℕ}(g:ℝ)(x:Positions N)(A B:RGen):
    inertia g x A B=inertia g x B A:=by
  unfold inertia contraction
  simp_rw [mul_comm (action A x _ _) (action B x _ _)]

def scalePositions{N:ℕ}(c:ℝ)(u:Positions N):Positions N:=fun a i=>c*u a i

theorem cross_scale {N:ℕ}(c d:ℝ)(u v:Positions N):
    contraction (scalePositions c u) (scalePositions d v)=c*d*contraction u v:=by
  unfold contraction scalePositions
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  ring

/-- Actual color-diagonal coupling of a local rotation gradient and
an independent external R connection in the same generator. The
diagonal tangent is in the physical matrix kinetic term; its source
charge is normalized as one generator A, not one fitted residue. -/
def coupledJet {N:ℕ}(A:RGen)(x:Positions N)(d s:ℝ):Scalars N:=
  diagonalScalars (scalePositions (d-s) (action A x))

theorem coupled_trace {N:ℕ}(g:ℝ)(A:RGen)(x:Positions N)(d s:ℝ):
    (∑I,(((coupledJet A x d s I)ᴴ*(coupledJet A x d s I)).trace).re)/(2*g^2)=
      inertia g x A A*(d-s)^2/2:=by
  unfold coupledJet inertia
  simp_rw [diagonal_cross_trace]
  rw [Finset.sum_comm]
  change contraction (scalePositions (d-s) (action A x)) (scalePositions (d-s) (action A x)) / _=_
  rw [cross_scale]
  ring

#print axioms actual_tangent
#print axioms actual_contraction
#print axioms inertia_kernel
#print axioms R_tangent_mod_color
#print axioms coupled_trace
end AdS5CFT4.Moduli.CoulombR
