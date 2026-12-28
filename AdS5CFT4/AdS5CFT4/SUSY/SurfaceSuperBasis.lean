import AdS5CFT4.SUSY.SurfaceSuperWeight
import AdS5CFT4.SUSY.SurfaceSUSYReal
import AdS5CFT4.SUSY.SchurKillingAdSDiracMatrix
/-! Actual frame change from the independently constructed product
Clifford matrices to the null twistor and SU4 weight frames.
The AdS radial generator is diagonal in the Q/S row split, the
normal Γ₂Γ₃ rotation weights are ±i, and the Dirac Hermitian form
becomes the same H used in SuperBlocks. The sphere tangent rotation
τ₃τ₄ has two weights of either sign and a positive definite Gram.
The sphere columns below have squared norm 2 (uniform; a rescale
by 1/√2 gives an orthonormal SU4 frame). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.Surface
open IIBSpin SchurKK

def h2:Bispinor:=(1/2:ℂ) • !![1,1;1,-1]
def aFrame:M:=fromBlocks h2 h2 (Complex.I • h2) ((-Complex.I) • h2)
def sRaw:M:=fromBlocks 1 1 (Complex.I • (1:Bispinor)) ((-Complex.I) • (1:Bispinor))
def sFrame:Matrix SchurKK.Spin F4 ℂ:=fun p j=>
 match p with
 | .inl i=>if j.val%2=i.val then 1 else 0
 | .inr i=>if j.val%2=i.val then if j.val<2 then Complex.I else -Complex.I else 0
def radSign:TMat:=diagonal (Sum.elim (fun _ : S2=> (1:ℂ)) (fun _ : S2=>-1))

lemma star_two:(starRingEnd ℂ) (2:ℂ)=2:=by
 rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]

lemma a_frame_unit:aFrameᴴ*aFrame=1:=by
 ext i j;rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [aFrame,h2,Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_sum_type,
  Fin.sum_univ_two,Matrix.one_apply,Complex.star_def,Complex.I_mul_I] <;>ring_nf <;>norm_num [pow_two,Complex.I_mul_I,star_two]
lemma a_frame_dirac:aFrameᴴ*diracH*aFrame=H:=by
 ext i j;rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [aFrame,h2,diracH,Γ,radial,H,Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_sum_type,
  Fin.sum_univ_two,Matrix.one_apply,Complex.star_def,Complex.I_mul_I] <;>ring_nf <;>norm_num [pow_two,Complex.I_mul_I,star_two]
lemma a_frame_radial:rGamma*aFrame=aFrame*radSign:=by
 rw [radSign]
 ext i j;rw [Matrix.mul_diagonal]
 rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [aFrame,h2,rGamma,rid,ga,scaleA,Γ,fourth,Matrix.mul_apply,Fintype.sum_sum_type,
  Fin.sum_univ_two,Matrix.one_apply,Complex.star_def,Complex.I_mul_I] <;>ring_nf <;>norm_num [pow_two,Complex.I_mul_I,star_two]
lemma a_frame_normal:(ga 2*ga 3)*aFrame=Complex.I • (aFrame*JT):=by
 unfold JT
 ext i j;rw [Matrix.smul_apply,Matrix.mul_diagonal]
 rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [aFrame,h2,ga,scaleA,Γ,off,sig,pauli,tWeight,Matrix.mul_apply,Fintype.sum_sum_type,
  Fin.sum_univ_two,Matrix.one_apply,Complex.star_def,Complex.I_mul_I] <;>ring_nf <;>norm_num [pow_two,Complex.I_mul_I,star_two]
lemma s_frame_gram:sFrameᴴ*sFrame=(2:ℂ) • (1:FMat):=by
 ext i j; simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
 fin_cases i <;>fin_cases j <;>
 norm_num [sFrame,Fintype.sum_sum_type,
  Fin.sum_univ_two,Matrix.one_apply,Complex.star_def,Complex.I_mul_I] <;>ring_nf <;>norm_num [pow_two,Complex.I_mul_I,star_two]
lemma s_frame_normal:(τ 3*τ 4)*sFrame=Complex.I • (sFrame*JF):=by
 have E:τ 3=Complex.I • (Γ 0*Γ 4):=τ_cast 3
 rw [E,show τ 4=-Γ 0 from τ_last,JF]
 ext i j;rw [Matrix.smul_apply,Matrix.mul_diagonal]
 rcases i with i|i <;>fin_cases i <;>fin_cases j <;>
 norm_num [sFrame,Γ,radial,fourth,fWeight,Matrix.mul_apply,Fintype.sum_sum_type,
  Fin.sum_univ_two,Matrix.one_apply,Complex.star_def,Complex.I_mul_I] <;>ring_nf <;>norm_num [pow_two,Complex.I_mul_I,star_two]

#print axioms a_frame_unit
#print axioms a_frame_dirac
#print axioms a_frame_radial
#print axioms a_frame_normal
#print axioms s_frame_gram
#print axioms s_frame_normal
end AdS5CFT4.SUSY.Super.Surface
