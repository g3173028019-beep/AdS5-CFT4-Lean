import AdS5CFT4.Moduli.OrbitSpace
import Mathlib.Analysis.Convex.Birkhoff
/-! Actual finite-color Hilbert–Schmidt kinetic distance between
two commuting scalar configurations, minimized over a common gauge
rotation. Reduce to the literal doubly stochastic weights |U_ij|². -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDistance
open Matrix Finset
open scoped Matrix

abbrev UnitaryColor(N:ℕ):=Matrix.unitaryGroup (Fin N) ℂ

def gaugeCost {N:ℕ}(X Y:Scalars N)(U:UnitaryColor N):ℝ:=
  ∑I:Fin 6,frobeniusSq (X I-U.val*Y I*U.valᴴ)
def intertwineCost {N:ℕ}(X Y:Scalars N)(U:UnitaryColor N):ℝ:=
  ∑I:Fin 6,frobeniusSq (X I*U.val-U.val*Y I)
def weight {N:ℕ}(U:UnitaryColor N):Matrix (Fin N) (Fin N) ℝ:=
  fun i j=>Complex.normSq (U.val i j)
def pairCost {N:ℕ}(x y:Positions N)(i j:Fin N):ℝ:=∑I:Fin 6,(x i I-y j I)^2
def weightedCost {N:ℕ}(x y:Positions N)(W:Matrix (Fin N) (Fin N) ℝ):ℝ:=
  ∑i:Fin N,∑j:Fin N,W i j*pairCost x y i j

theorem right_unitary_norm {N:ℕ}(A:Color N)(U:UnitaryColor N):
    frobeniusSq (A*U.val)=frobeniusSq A:=by
  apply Complex.ofReal_injective
  rw [←trace_adjoint_mul_self,←trace_adjoint_mul_self]
  calc
    _=((U.valᴴ*(Aᴴ*A))*U.val).trace:=by rw [Matrix.conjTranspose_mul];congr 1;noncomm_ring
    _=(U.val*(U.valᴴ*(Aᴴ*A))).trace:=Matrix.trace_mul_comm _ _
    _=_:=by rw [←Matrix.mul_assoc,←Matrix.star_eq_conjTranspose,Unitary.mul_star_self_of_mem U.prop,one_mul]

theorem gauge_intertwine_eq {N:ℕ}(X Y:Scalars N)(U:UnitaryColor N):
    gaugeCost X Y U=intertwineCost X Y U:=by
  unfold gaugeCost intertwineCost
  apply sum_congr rfl;intro I _
  rw [←right_unitary_norm _ U,sub_mul,Matrix.mul_assoc (U.val*Y I),←Matrix.star_eq_conjTranspose,
    Matrix.UnitaryGroup.star_mul_self U, mul_one]

theorem row_sum {N:ℕ}(U:UnitaryColor N)(i:Fin N):∑j:Fin N,weight U i j=1:=by
  have H:=congrArg (fun A:Color N=>A i i) (Unitary.mul_star_self_of_mem U.prop)
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.one_apply_eq,
    Complex.star_def,Complex.mul_conj] at H
  exact_mod_cast H

theorem col_sum {N:ℕ}(U:UnitaryColor N)(j:Fin N):∑i:Fin N,weight U i j=1:=by
  have H:=congrArg (fun A:Color N=>A j j) (Matrix.UnitaryGroup.star_mul_self U)
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.one_apply_eq,
    Complex.star_def] at H
  have E(i:Fin N):starRingEnd ℂ (U.val i j)*U.val i j=(Complex.normSq (U.val i j):ℂ):=by
    rw [mul_comm,Complex.mul_conj]
  simp_rw [E] at H
  exact_mod_cast H

theorem weight_doubly_stochastic {N:ℕ}(U:UnitaryColor N):
    weight U∈doublyStochastic ℝ (Fin N):=
  mem_doublyStochastic_iff_sum.mpr ⟨fun i j=>Complex.normSq_nonneg _,row_sum U,col_sum U⟩

theorem cost_exact {N:ℕ}(x y:Positions N)(U:UnitaryColor N):
    gaugeCost (diagonalScalars x) (diagonalScalars y) U=weightedCost x y (weight U):=by
  rw [gauge_intertwine_eq]
  unfold intertwineCost frobeniusSq weightedCost pairCost weight
  have E(I:Fin 6)(i j:Fin N):
      Complex.normSq ((diagonalScalars x I*U.val-U.val*diagonalScalars y I) i j)=
      Complex.normSq (U.val i j)*(x i I-y j I)^2:=by
    simp only [diagonalScalars,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [mul_comm (U.val i j),←sub_mul,←Complex.ofReal_sub,Complex.normSq_mul,Complex.normSq_ofReal]
    ring
  simp_rw [E]
  calc
    _=(∑j:Fin N,∑I:Fin 6,∑i:Fin N,Complex.normSq (U.val i j)*(x i I-y j I)^2):=sum_comm
    _=(∑j:Fin N,∑i:Fin N,∑I:Fin 6,Complex.normSq (U.val i j)*(x i I-y j I)^2):=by
      apply sum_congr rfl;intro j _;exact sum_comm
    _=(∑i:Fin N,∑j:Fin N,∑I:Fin 6,Complex.normSq (U.val i j)*(x i I-y j I)^2):=sum_comm
    _=_:=by simp_rw [mul_sum]

#print axioms right_unitary_norm
#print axioms gauge_intertwine_eq
#print axioms weight_doubly_stochastic
#print axioms cost_exact
end AdS5CFT4.Moduli.CoulombDistance
