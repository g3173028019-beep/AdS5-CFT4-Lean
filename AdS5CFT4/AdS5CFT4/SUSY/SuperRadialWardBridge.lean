import AdS5CFT4.SUSY.SuperRadialLong

/-! Convert the checked eigenblock back to the physical
polarization roots of the arbitrary paired-charge Ward
polynomial, avoiding any convention-dependent reciprocal
ambiguity. -/
noncomputable section
namespace AdS5CFT4.SUSY.SuperRadial
open Blocks Long2222 Polynomial

def physicalFactor(x y r s:ℂ):ℂ:=(1-x*r)*(1-x*s)*(1-y*r)*(1-y*s)
lemma inverse_ward(x y a b:ℂ)(ha:a≠0)(hb:b≠0):
 wardP x y a b=(a*b)^2*physicalFactor x y a⁻¹ b⁻¹:=by
 unfold wardP physicalFactor
 field_simp [ha,hb];ring

theorem physical_long_block(Δ:ℂ)(ℓ n m:ℕ)(x y a b:ℂ)(ha:a≠0)(hb:b≠0)(ab:a≠b):
 longBlock Δ ℓ n m x y a b=
 - physicalFactor x y a⁻¹ b⁻¹*atomic Δ ℓ x y*(RChannel.harmonic n m).evalEval a⁻¹ b⁻¹:=by
 unfold longBlock dressed separated
 rw [internal_polynomial n m ha hb ab,inverse_ward x y a b ha hb]
 field_simp [ha,hb] <;>ring

/-- Every long eigenblock has the homogeneous Ward-zero
twists independently, not just after a full OPE sum. -/
theorem long_twists(Δ:ℂ)(ℓ n m:ℕ)(x y a b:ℂ):
 longBlock Δ ℓ n m a y a b=0∧longBlock Δ ℓ n m b y a b=0∧
 longBlock Δ ℓ n m x a a b=0∧longBlock Δ ℓ n m x b a b=0:=by
 simp [longBlock,dressed,separated,wardP]
#print axioms physical_long_block
#print axioms long_twists
end AdS5CFT4.SUSY.SuperRadial
