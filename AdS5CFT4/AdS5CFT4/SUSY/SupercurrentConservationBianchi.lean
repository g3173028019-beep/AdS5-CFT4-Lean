import AdS5CFT4.SUSY.MWBianchiGamma
/-! The canonical ten-slot supercurrent j^M=1/2 F_ij Γ^iΓ^jΓ^M ψ.
Its actual differentiated curvature multiplies the odd spinor
on the opposite side of the Clifford triple from the supersymmetry
variation. The Bianchi contraction therefore has the *opposite*
sign, computed from the independently verified Clifford algebra. -/
noncomputable section
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open Matrix BigOperators IIBSpin MWBianchi

def rightRaw(T:Jet ℂ):M32:=∑i:I10,∑j:I10,∑k:I10,T i j k • (g10 j*g10 k*g10 i)
theorem right_bianchi(T:Jet ℂ)(sk:∀i j k,T i k j= -T i j k)
 (diag:∀i j,T i j j=0)(cyc:∀i j k,T i j k+T j k i+T k i j=0):
 rightRaw T=(-2:ℂ) • divergence T:=by
 unfold rightRaw
 conv_lhs =>
  enter [2,i,2,j,2,k]
  rw [left_cycle i j k,metric_symm j i,metric_symm k i]
 simp only [smul_add,smul_sub,smul_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 have A:(∑i:I10,∑j:I10,∑k:I10,(T i j k*(2*metric i j)) • g10 k)=
    (2:ℂ) • divergence T:=by
  rw [←metric_div T]
  simp only [Finset.smul_sum,smul_smul];simp [mul_comm,mul_left_comm]
 have B:(∑i:I10,∑j:I10,∑k:I10,(T i j k*(2*metric i k)) • g10 j)=
    (2:ℂ) • (-divergence T):=by
  rw [←metric_swap T sk]
  simp only [Finset.smul_sum,smul_smul];simp [mul_comm,mul_left_comm]
 rw [A,B]
 change raw T-(2:ℂ) • divergence T+(2:ℂ) • (-divergence T)=_
 rw [actual_bianchi_contract T sk diag cyc]
 module
#print axioms right_bianchi
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
