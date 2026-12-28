import AdS5CFT4.SUSY.BMNMatrixPolynomialRing
/-! Trace invariance of every literal matrix word under a
common scalar-valued inverse pair. Odd coefficients in the
matrix need not commute with each other: only scalar central
matrix entries are moved across them. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset Matrix
open scoped Classical BigOperators
def liftColor {N:ℕ} (g:Mat N):PMat N:=(algebraMap (R N) (Poly N)).mapMatrix g

lemma central_trace_cyclic {N:ℕ} (g:Mat N) (X:PMat N):
    trace (liftColor g*X)=trace (X*liftColor g):=by
  unfold trace
  simp only [Matrix.diag,Matrix.mul_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change (algebraMap (R N) (Poly N) (g j i))*X i j=X i j*(algebraMap (R N) (Poly N) (g j i))
  exact Algebra.commutes _ _

theorem trace_conjugation {N:ℕ} (g h:Mat N) (H:h*g=1) (X:PMat N):
    trace (liftColor g*X*liftColor h)=trace X := by
  rw [←central_trace_cyclic,←mul_assoc]
  have J:liftColor h*liftColor g=1:=by
    rw [liftColor,liftColor,←map_mul,H,map_one]
  rw [J,one_mul]

theorem conjugated_product {N:ℕ} (g h:Mat N) (H:h*g=1) (X Y:PMat N):
    (liftColor g*X*liftColor h)*(liftColor g*Y*liftColor h)=liftColor g*(X*Y)*liftColor h := by
  have J:liftColor h*liftColor g=1:=by
    rw [liftColor,liftColor,←map_mul,H,map_one]
  calc
    _=liftColor g*X*(liftColor h*liftColor g)*Y*liftColor h:=by noncomm_ring
    _=_:=by rw [J,mul_one,mul_assoc (liftColor g) X Y]

#print axioms trace_conjugation
#print axioms conjugated_product
end AdS5CFT4.SUSY.BMNMatrix
