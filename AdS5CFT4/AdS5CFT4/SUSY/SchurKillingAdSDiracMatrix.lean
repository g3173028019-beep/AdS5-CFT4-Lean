import AdS5CFT4.SUSY.SchurKillingBilinear
/-! Dirac adjoint of the actual Lorentzian AdS5 gamma matrices.
The time direction is genuinely anti-Hermitian, unlike the
spacelike Clifford generators. H=iγ^0 gives the skew Dirac
adjoint identity needed for a real Killing-spinor bilinear. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
open SchurKK SpinBilinear
def diracH:M:=Γ 0
theorem lower_adjoint(i:Fin 5):(gLower i)ᴴ*diracH= -(diracH*gLower i):=by
 fin_cases i<;>ext a b<;>rcases a with a|a<;>rcases b with b|b<;>fin_cases a<;>fin_cases b<;>
 norm_num [gLower,η,ga,scaleA,diracH,Γ,radial,off,fourth,sig,pauli,Matrix.fromBlocks,
  Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
  Matrix.one_apply,Complex.I_mul_I,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
lemma lower_cliff(i j:Fin 5):
 gLower i*gLower j+gLower j*gLower i=
 (if i=j then (2*(η i:ℂ)) • (1:M) else 0):=by
 have T:gLower i*gLower j+gLower j*gLower i=
  (η i*η j) • (ga i*ga j+ga j*ga i):=by
  unfold gLower
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_add]
  rw [mul_comm (η j) (η i)]
 rw [T,ga_cliff]
 by_cases H:i=j
 · subst j;rw [if_pos rfl,if_pos rfl]
   fin_cases i<;>norm_num [η,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
 · simp [H]
lemma lower_diag(i:Fin 5):gLower i*gLower i=(η i:ℂ) • (1:M):=by
 have E:=lower_cliff i i
 rw [if_pos rfl] at E
 ext a b
 have H:=congrArg (fun X:M=>X a b) E
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at H⊢
 linear_combination H/2
lemma conn_dirac(z:ℝ)(i:Fin 5):(conn z i)ᴴ*diracH= -(diracH*conn z i):=by
 by_cases H:i=rid
 · subst i;rw [conn_radial];simp
 · have A:gLower rid*gLower i= -(gLower i*gLower rid):=by
    rw [lower_radial,lower_anticomm i H,neg_neg]
   have T:(gLower i*gLower rid)ᴴ*diracH= -(diracH*(gLower i*gLower rid)):=by
    calc
     _=(gLower rid)ᴴ*((gLower i)ᴴ*diracH):=by rw [Matrix.conjTranspose_mul,mul_assoc]
     _=(gLower rid)ᴴ*(-(diracH*gLower i)):=by rw [lower_adjoint]
     _=diracH*(gLower rid*gLower i):=by
      rw [mul_neg,←mul_assoc,lower_adjoint,neg_mul,neg_neg,mul_assoc]
     _=_:=by rw [A,mul_neg]
   rw [conn_boundary z i H,←lower_radial,Matrix.conjTranspose_smul,smul_mul_assoc,T,mul_smul_comm,
    show star (-1/(2*(z:ℂ)))=(-1/(2*(z:ℂ))) by simp,smul_neg]

#print axioms lower_adjoint
#print axioms lower_cliff
#print axioms conn_dirac
end AdS5CFT4.SUSY.IIBSpin
