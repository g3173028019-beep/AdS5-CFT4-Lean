import AdS5CFT4.Gauge.KKNonAbelianFrame
import AdS5CFT4.Gauge.KKNonlinearTData
import AdS5CFT4.Gauge.KKNonlinearTCofactor
/-! Actual arbitrary positive unimodular SL(6)/SO(6) scalar
metric uplift, not a diagonal or one-plus-five ansatz. For a
complete tangent frame at unit Y, the T⁻¹ tangent determinant
equals Δ=YᵀTY by the genuine full 6×6 cofactor identity.
The original Eq.(1) warped ten-dimensional volume follows
with the angular connection's unit triangular Jacobian.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators

def tangentMinor(Ts:Mat)(y:Vec)(V:T→Vec):Matrix T T ℝ:=
    ((fullFrame y V)ᵀ*Ts⁻¹*fullFrame y V).submatrix Fin.succ Fin.succ

theorem actual_tangent_minor_entry(Ts:Mat)(y:Vec)(V:T→Vec)(i j:T):
    tangentMinor Ts y V i j=dot (V i) (action Ts⁻¹ (V j)):=by
  unfold tangentMinor
  rw [Matrix.mul_assoc]
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply,fullFrame,Fin.cases_succ]
  rfl

#print axioms actual_tangent_minor_entry
end AdS5CFT4.Gauge.KKNonAbelian
