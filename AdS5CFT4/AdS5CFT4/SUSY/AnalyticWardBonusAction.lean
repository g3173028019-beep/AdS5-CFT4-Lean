import AdS5CFT4.SUSY.AnalyticWardBlocks

/-! The actual bonus coordinate rescaling is conjugation by
diag(zI₂,I₂) on analytic (2|2) supermatrices. It normalizes the
fractional action and leaves the weighted supertrace invariant.
This is an algebraic statement of the source rephasing, not
an assumption that all interacting observables preserve it. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.AnalyticWard
variable {R:Type*}[Field R]
def bonusD(z:R):MCell R:=fromBlocks (z • (1:M2 R)) 0 0 1
lemma bonus_inverse(z:R)(hz:z≠0):bonusD z⁻¹*bonusD z=1:=by
 simp [bonusD,Matrix.fromBlocks_multiply,←smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hz,Matrix.fromBlocks_one]
def bonusAdj(z:R)(X:MCell R):MCell R:=bonusD z*X*bonusD z⁻¹
theorem bonus_blocks(z:R)(hz:z≠0)(x y l p:M2 R):
 bonusAdj z (fromBlocks x l p y)=fromBlocks x (z•l) (z⁻¹•p) y:=by
 simp [bonusAdj,bonusD,Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ hz,mul_inv_cancel₀ hz]
lemma bonus_add(z:R)(X Y:MCell R):bonusAdj z (X+Y)=bonusAdj z X+bonusAdj z Y:=by
 simp [bonusAdj,mul_add,add_mul]
lemma bonus_mul(z:R)(hz:z≠0)(X Y:MCell R):
 bonusAdj z (X*Y)=bonusAdj z X*bonusAdj z Y:=by
 symm
 unfold bonusAdj
 calc
  _=bonusD z*X*(bonusD z⁻¹*bonusD z)*Y*bonusD z⁻¹:=by simp only [mul_assoc]
  _=_:=by rw [bonus_inverse z hz];simp [mul_assoc]
theorem bonus_fractional(z:R)(hz:z≠0)(X A B C D:MCell R):
 bonusAdj z (delta X A B C D)=delta (bonusAdj z X) (bonusAdj z A) (bonusAdj z B) (bonusAdj z C) (bonusAdj z D):=by
 simp [delta,bonus_add,bonus_mul z hz]
theorem bonus_weight(z:R)(hz:z≠0)(X:MCell R):supertrace (bonusAdj z X)=supertrace X:=by
 rw [←Matrix.fromBlocks_toBlocks X]
 rw [bonus_blocks z hz]
 simp [supertrace]
#print axioms bonus_blocks
#print axioms bonus_fractional
#print axioms bonus_weight
end AdS5CFT4.SUSY.AnalyticWard
