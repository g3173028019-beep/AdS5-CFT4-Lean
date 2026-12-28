import AdS5CFT4.Moduli.CoulombTenCubic
/-! Off-shell contraction of the actual cubic color vertex equals
the difference of two inverse vector operators. This stronger
identity is not vacuous on the collinear real null three-point
shell. The on-shell Ward vanishing is its direct corollary. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge ScalarPhoton Finset
open scoped BigOperators

theorem dot10_zero_left (u:Cov10):dot10 0 u=0:=by rw [dot10_symm 0 u,dot10_zero]

theorem cube_first_add(P Q R u u' v w:Cov10):
    cubeVertex P Q R (u+u') v w=cubeVertex P Q R u v w+cubeVertex P Q R u' v w:=by
  unfold cubeVertex
  simp only [dot10_add_left,dot10_add_right]
  ring

theorem cube_first_smul(P Q R u v w:Cov10)(t:ℝ):
    cubeVertex P Q R (t • u) v w=t*cubeVertex P Q R u v w:=by
  unfold cubeVertex
  simp only [dot10_smul_left,dot10_smul_right]
  ring

theorem cube_first_sub(P Q R u u' v w:Cov10):
    cubeVertex P Q R (u-u') v w=cubeVertex P Q R u v w-cubeVertex P Q R u' v w:=by
  unfold cubeVertex
  simp only [dot10_sub_left,dot10_sub_right]
  ring

theorem cube_contract_first(P Q R v w:Cov10)(cons:P+Q+R=0):
    cubeVertex P Q R P v w=(dot10 R R-dot10 Q Q)*dot10 v w+
      dot10 Q v*dot10 Q w-dot10 R v*dot10 R w:=by
  have H:P= -(Q+R):=eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using cons)
  subst P
  unfold cubeVertex
  simp only [dot10_sub_left,dot10_neg_left,dot10_add_left,dot10_neg_right,dot10_add_right,
    dot10_symm Q R,dot10_symm v Q,dot10_symm v R,dot10_symm w Q,dot10_symm w R,dot10_symm w v]
  ring

theorem cube_first_on_shell(P Q R v w:Cov10)(cons:P+Q+R=0)
    (Qn:dot10 Q Q=0)(Rn:dot10 R R=0)(Qv:dot10 Q v=0)(Rw:dot10 R w=0):
    cubeVertex P Q R P v w=0:=by
  rw [cube_contract_first P Q R v w cons,Qn,Rn,Qv,Rw]
  ring

def inverseTensor(P u:Cov10):Cov10:=dot10 P P • u-dot10 P u • P

theorem actual_inverse_contraction(P Q R v w:Cov10)(cons:P+Q+R=0):
    cubeVertex P Q R P v w=dot10 (inverseTensor R v-inverseTensor Q v) w:=by
  rw [cube_contract_first P Q R v w cons]
  unfold inverseTensor
  simp only [dot10_sub_left,dot10_smul_left]
  ring

theorem actual_root_ward {N:ℕ}(x:Positions N)(a b c:Fin N)
    (hab:b≠a)(hbc:c≠b)(hca:a≠c)(p q r:V4)(v w:Cov10)
    (cons:p+q+r=0)
    (hq:dot10 (fullMomentum x b c q) (fullMomentum x b c q)=0)
    (hr:dot10 (fullMomentum x c a r) (fullMomentum x c a r)=0)
    (hv:dot10 (fullMomentum x b c q) v=0)(hw:dot10 (fullMomentum x c a r) w=0):
    ev 0 (rawThree x (rootWave a b p (fullMomentum x a b p))
      (rootWave b c q v) (rootWave c a r w))=0:=by
  rw [actual_three_vertex x a b c hab hbc hca,
    cube_first_on_shell _ _ _ _ _ (momentum_color_sum x a b c p q r cons) hq hr hv hw]
  simp

#print axioms cube_contract_first
#print axioms actual_inverse_contraction
#print axioms actual_root_ward
end AdS5CFT4.Moduli.CoulombLongitudinal
