import AdS5CFT4.SUSY.RChannelStressProjection
/-! The genuine R-harmonic projection of the original 2222 Ward
polynomial, in the lightcone limit. Normalize the singlet to
Y00/(-2), the antisymmetric 15 to -Y10/6 (the odd-spin
orientation), and 20-prime to Y11/(-6). These changes are fixed
Clebsch conventions, not dimension-dependent OPE factors. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected

def singWeight(z w:ℝ):ℝ:= -2*wardCoeff z w (0,0)
def adjWeight(z w:ℝ):ℝ:= -6*wardCoeff z w (1,0)
def chargeWeight(z w:ℝ):ℝ:= -6*wardCoeff z w (1,1)

theorem true_projected_ward(ξ z w H:ℝ)(n m:ℕ)(hm:m ≤ n)(hi:(n,m)∈stressLabels):
 projection n m (fullBody ξ z w H)-
 projection n m (freeBody ξ (z*w) (z*w/((1-z)*(1-w))))=H*wardCoeff z w (n,m):=by
 rw [full_projected ξ z w H n m hm,free_projected _ _ _ n m hm]
 simp [hi]

theorem actual_lightcone_R(z:ℝ):
 singWeight z 0=1-z+z^2/6 ∧
 adjWeight z 0=z*(1-z/2) ∧
 chargeWeight z 0=z^2/2 ∧
 wardCoeff z 0 (2,0)=0 ∧ wardCoeff z 0 (2,1)=0 ∧ wardCoeff z 0 (2,2)=0:=by
 norm_num [singWeight,adjWeight,chargeWeight,wardCoeff]
 repeat' constructor <;> (try norm_num) <;> ring

#print axioms true_projected_ward
#print axioms actual_lightcone_R
end AdS5CFT4.Protected.NeutralTwist
