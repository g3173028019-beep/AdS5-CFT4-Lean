import AdS5CFT4.Gauge.TwistedTriangleEinstein
/-! All selected constant-scalar original bosonic field equations of
the positive triangle fixed point. In particular the common scalar
force is not assumed zero before the trace-free projection. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.Triangle
open Real
open AdS5CFT4.Protected.Cartan
open scoped BigOperators
def actualScalarForce (L r y:ℝ)(a:ThreeR)(i:Fin 3):ℝ:=
    4/(L^2*X a i)-1/(X a i)^2*fSq (radius3 L a) 0 (radius2Sq L a) r y L (a i)/2
theorem true_scalar_force {a:ThreeR}(ha:Positive a){L r y:ℝ}(hl:0<L)(hy:0<y)(i:Fin 3):
    actualScalarForce L r y a i=E a/L^2:=by
  rw [actualScalarForce,actual_norm (radius2_pos ha hl) hy]
  have J:=magnetic_factor ha hl i
  have K:=constant_scalar_force ha i
  linear_combination (norm:=ring_nf) -J+K/L^2

def projectedScalar (L r y:ℝ)(a:ThreeR)(i:Fin 3):ℝ:=
    actualScalarForce L r y a i-(∑j:Fin 3,actualScalarForce L r y a j)/3
theorem actual_all_rows {a:ThreeR}(ha:Positive a){L r y:ℝ}(hl:0<L)(hr:0<r)(hy:0<y):
    fullEinstein L (radius3 L a) (radius2Sq L a) r y a ∧
    (∀i,projectedScalar L r y a i=0) ∧
    (∀i:Fin 3,∀j:I,1/(X a i)^2*maxwell (radius3 L a) 0 (radius2Sq L a) r y L (a i) j=0) ∧
    (∀p q:Fin 3,∀i j k l:I,F L (a p) y i j*F L (a q) y k l-
      F L (a p) y i k*F L (a q) y j l+F L (a p) y i l*F L (a q) y j k=0):=by
  refine ⟨actual_original_Einstein ha hl hr hy,?_,?_,?_⟩
  · intro i
    unfold projectedScalar
    simp_rw [true_scalar_force ha hl hy]
    simp [Fin.sum_univ_three] <;>ring
  · intro i j
    rw [maxwell_actual (radius2_pos ha hl) hy,mul_zero]
  · intro p q i j k l
    exact CS_zero _ _ _ _ _ _ _ _
#print axioms true_scalar_force
#print axioms actual_all_rows
end AdS5CFT4.Gauge.TwistedMagnetic.Triangle
