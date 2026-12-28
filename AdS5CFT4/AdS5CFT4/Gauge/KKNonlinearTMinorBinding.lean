import AdS5CFT4.Gauge.KKNonlinearTMinor
/-! Pending fixed-dimension corollary of the checked generic cofactor. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators
theorem actual_unimodular_tangent_minor(Ts:Mat)(hT:Ts.det=1)(y:Vec)(V:T→Vec)(hf:orthFrame y V):
    (tangentMinor Ts y V).det=delta Ts y:=by
  calc (tangentMinor Ts y V).det=((fullFrame y V)ᵀ*Ts*fullFrame y V) 0 0:=
      actual_conjugate_minor (n:=5) Ts (fullFrame y V) hT hf
       _=delta Ts y:=by
          rw [Matrix.mul_assoc]
          simp only [Matrix.mul_apply,Matrix.transpose_apply,fullFrame,Fin.cases_zero]
          rfl
#print axioms actual_unimodular_tangent_minor
end AdS5CFT4.Gauge.KKNonAbelian
