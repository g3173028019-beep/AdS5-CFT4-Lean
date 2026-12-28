import AdS5CFT4.Moduli.VacuumCurves
import AdS5CFT4.Moduli.VectorHiggs
/-! Actual moving commuting Coulomb vacuum, with a common unitary
motion and arbitrary changing eigenvalues. Evaluate the original
Hermitian covariant time derivative, including the independent
connection. The time jet is realized by the previously constructed
actual matrix curve, not just a postulated tangent vector. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

def velocity {N:ℕ}(x v:Positions N)(K:Color N):Scalars N:=
  fun I=>gaugeVariation x K I+diagonalScalars v I
def dTime {N:ℕ}(x v:Positions N)(K A:Color N):Scalars N:=
  fun I=>velocity x v K I+(-Complex.I) • bracket A (diagonalScalars x I)

theorem actual_velocity {N:ℕ}(x v:Positions N){K:Color N}(hK:K.IsHermitian)(I:Fin 6):
    HasDerivAt (fun t:ℝ=>bentFields x hK (diagonalScalars v) t I) (velocity x v K I) 0:=
  bentFields_velocity x hK (diagonalScalars v) I

theorem physical_4d_jet {N:ℕ}(p:Gauge.Point)(μ:Gauge.Space)(x v:Positions N)(K A:Color N)
    (X:Fin 6→Gauge.Colour N Gauge.Smooth)(C:Gauge.Connection N Gauge.Smooth)
    (hx:∀I,Gauge.evColour p (X I)=diagonalScalars x I)
    (hv:∀I,Gauge.evColour p (Gauge.entryD Gauge.continuum μ (X I))=velocity x v K I)
    (hA:Gauge.evColour p (C μ)=A)(I:Fin 6):
    Gauge.evColour p (Gauge.physicalD C μ (X I))=dTime x v K A I:=by
  rw [evaluate_physicalD,hx,hv,hA,dTime]

theorem residual_jet {N:ℕ}(x v:Positions N)(K A:Color N)(I:Fin 6):
    dTime x v K A I=diagonalScalars v I+gaugeVariation x (K-A) I:=by
  unfold dTime velocity gaugeVariation bracket
  simp only [sub_mul,mul_sub,smul_sub,neg_smul]
  abel

theorem physical_hermitian {N:ℕ}(x v:Positions N){K A:Color N}(hK:K.IsHermitian)(hA:A.IsHermitian):
    HermitianScalars (dTime x v K A):=by
  intro I
  rw [residual_jet]
  exact (diagonalScalars_hermitian v I).add (gaugeVariation_Hermitian x (hK.sub hA) I)

theorem entry_jet {N:ℕ}(x v:Positions N)(K A:Color N)(I:Fin 6)(a b:Fin N):
    dTime x v K A I a b=(diagonalScalars v I a b)+(-Complex.I)*(K-A) a b*(displacement x a b I:ℂ):=by
  rw [residual_jet,Matrix.add_apply,gaugeVariation_entry]

theorem entry_norm {N:ℕ}(x v:Positions N)(K A:Color N)(I:Fin 6)(a b:Fin N):
    Complex.normSq (dTime x v K A I a b)=
      (if a=b then (v a I)^2 else 0)+(displacement x a b I)^2*Complex.normSq ((K-A) a b):=by
  rw [entry_jet]
  by_cases h:a=b
  · subst b
    simp [diagonalScalars,displacement,Complex.normSq_ofReal,pow_two]
  · rw [if_neg h,diagonalScalars,Matrix.diagonal_apply_ne _ h,zero_add,zero_add,
      Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_I,one_mul,
      Complex.normSq_ofReal,mul_comm,pow_two]

#print axioms actual_velocity
#print axioms physical_4d_jet
#print axioms entry_norm
end AdS5CFT4.Moduli.CoulombKinetic
