import AdS5CFT4.SUSY.SurfaceD3Volume
/-! The actual surface D3 volume simplifies to an exact expression
in the radial and rotating transverse Clifford factors. The
identity exposes why the tilt parameter cancels from the
preserved seed projector. No approximation in sinh u. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

lemma low_anti(i j:Fin 5)(h:i≠j):gLower i*gLower j= -(gLower j*gLower i):=by
 have E:=lower_cliff i j
 rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
lemma low2_sq:gLower 2*gLower 2=1:=by rw [lower_diag];norm_num [η]
lemma low3_sq:gLower 3*gLower 3=1:=by rw [lower_diag];norm_num [η]
lemma an_sq(ψ:ℝ):an ψ*an ψ=1:=by
 unfold an
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,low2_sq,low3_sq,low_anti 3 2 (by decide),smul_neg]
 have E:((cos ψ:ℂ)^2+(sin ψ:ℂ)^2)=1:=by exact_mod_cast (show cos ψ^2+sin ψ^2=1 by rw [add_comm];exact Real.sin_sq_add_cos_sq ψ)
 calc
  _=((cos ψ:ℂ)^2+(sin ψ:ℂ)^2) • (1:M):=by module
  _=_:=by rw [E,one_smul]
lemma an_am(ψ:ℝ):an ψ*am ψ=gLower 2*gLower 3:=by
 unfold an am
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,low2_sq,low3_sq,low_anti 3 2 (by decide),smul_neg]
 have E:((cos ψ:ℂ)^2+(sin ψ:ℂ)^2)=1:=by exact_mod_cast (show cos ψ^2+sin ψ^2=1 by rw [add_comm];exact Real.sin_sq_add_cos_sq ψ)
 calc
  _=((cos ψ:ℂ)^2+(sin ψ:ℂ)^2) • (gLower 2*gLower 3):=by module
  _=_:=by rw [E,one_smul]
lemma N_square(ψ:ℝ):n16 ψ*n16 ψ=1:=by rw [n16,aK_mul,an_sq,aK_one]
lemma R_square:ar*ar=1:=by rw [ar,aK_mul,r_square,aK_one]
lemma surface_aK_neg(A:M):aK (-A)= -(aK A):=by rw [←neg_one_smul ℂ A,aK_smul,neg_one_smul]
lemma R_N(ψ:ℝ):ar*n16 ψ= -(n16 ψ*ar):=by
 unfold ar n16
 rw [aK_mul,aK_mul]
 have E:rGamma*an ψ= -(an ψ*rGamma):=by
  rw [an,mul_add,mul_smul_comm,mul_smul_comm,
    show rGamma*gLower 2= -(gLower 2*rGamma) by rw [lower_anticomm 2 (by decide),neg_neg],
    show rGamma*gLower 3= -(gLower 3*rGamma) by rw [lower_anticomm 3 (by decide),neg_neg],
    smul_neg,smul_neg,←neg_add,add_mul,smul_mul_assoc,smul_mul_assoc]
 rw [E,surface_aK_neg]
lemma R_M(ψ:ℝ):ar*m16 ψ= -(m16 ψ*ar):=by
 unfold ar m16
 rw [aK_mul,aK_mul]
 have E:rGamma*am ψ= -(am ψ*rGamma):=by
  rw [am,mul_add,mul_smul_comm,mul_smul_comm,
    show rGamma*gLower 2= -(gLower 2*rGamma) by rw [lower_anticomm 2 (by decide),neg_neg],
    show rGamma*gLower 3= -(gLower 3*rGamma) by rw [lower_anticomm 3 (by decide),neg_neg],
    smul_neg,smul_neg,←neg_add,add_mul,smul_mul_assoc,smul_mul_assoc]
 rw [E,surface_aK_neg]
lemma lowE_comm(i:Fin 5)(h0:i≠0)(h1:i≠1):
 (gLower 0*gLower 1)*gLower i=gLower i*(gLower 0*gLower 1):=by
 rw [mul_assoc,low_anti 1 i h1.symm,mul_neg,←mul_assoc,low_anti 0 i h0.symm,neg_mul,neg_neg,mul_assoc]
lemma E_R:ep*ar=ar*ep:=by
 rw [ep,ar,aK_mul,aK_mul,←lower_radial,lowE_comm rid (by decide) (by decide)]
lemma E_N(ψ:ℝ):ep*n16 ψ=n16 ψ*ep:=by
 rw [ep,n16,aK_mul,aK_mul,an,mul_add,mul_smul_comm,mul_smul_comm,
  lowE_comm 2 (by decide) (by decide),lowE_comm 3 (by decide) (by decide),add_mul,smul_mul_assoc,smul_mul_assoc]
lemma E_square:ep*ep=1:=by
 unfold ep
 rw [aK_mul,show (gLower 0*gLower 1)*(gLower 0*gLower 1)=gLower 0*(gLower 1*gLower 0)*gLower 1 by noncomm_ring,
  low_anti 1 0 (by decide),mul_neg,neg_mul,show gLower 0*(gLower 0*gLower 1)*gLower 1=(gLower 0*gLower 0)*(gLower 1*gLower 1) by noncomm_ring,
  lower_diag,lower_diag]
 simp [η,aK_one,aK_smul]
lemma E_NM(ψ:ℝ):ep*n16 ψ*m16 ψ=(-Complex.I) • ar:=by
 unfold ep n16 m16 ar
 rw [aK_mul,aK_mul,show gLower 0*gLower 1*an ψ*am ψ=gLower 0*gLower 1*(an ψ*am ψ) by noncomm_ring,
    an_am,←mul_assoc,gLower_word,aK_smul]
lemma E_M(ψ:ℝ):ep*m16 ψ=(-Complex.I) • (n16 ψ*ar):=by
 calc
  _=n16 ψ*(ep*n16 ψ*m16 ψ):=by
   rw [←mul_assoc (n16 ψ) (ep*n16 ψ) (m16 ψ),←mul_assoc (n16 ψ) ep (n16 ψ),←E_N,
     mul_assoc ep,N_square,mul_one]
  _=_:=by rw [E_NM,mul_smul_comm]
lemma E_RM(ψ:ℝ):ep*ar*m16 ψ=Complex.I • n16 ψ:=by
 rw [E_R,mul_assoc,E_M,mul_smul_comm,←mul_assoc,R_N,neg_mul,mul_assoc,R_square,mul_one,smul_neg,neg_smul,neg_neg]

def w16(τs:M):M16:=ep*k16 τs
def seedGate(τs:M):M16:=ar*w16 τs
lemma W_R(τs:M):w16 τs*ar=ar*w16 τs:=by
 unfold w16
 rw [mul_assoc,show k16 τs*ar=ar*k16 τs from (crossK _ _).symm,←mul_assoc,E_R,mul_assoc]
lemma W_N(τs:M)(ψ:ℝ):w16 τs*n16 ψ=n16 ψ*w16 τs:=by
 unfold w16
 rw [mul_assoc,show k16 τs*n16 ψ=n16 ψ*k16 τs from (crossK _ _).symm,
  ←mul_assoc,E_N,mul_assoc]

lemma raw_universal(σ:ℂ)(E R N M K:M16)
 (er:E*R=R*E)(en:E*N=N*E)(erm:E*R*M=Complex.I • N)(enm:E*N*M=(-Complex.I) • R):
 E*(R+σ • N)*(K-(Complex.I*σ) • M)=(R+σ • N)*(E*K)+σ • N-σ^2 • R:=by
 have A:E*(R+σ • N)*(K-(Complex.I*σ) • M)=(E*R)*K+σ • ((E*N)*K)-
   (Complex.I*σ) • (E*R*M)-(σ*(Complex.I*σ)) • (E*N*M):=by
  simp only [mul_add,add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,sub_smul]
  module
 rw [A,erm,enm,er,en,smul_smul,smul_smul]
 have J1:(Complex.I*σ)*Complex.I= -σ:=by rw [mul_comm Complex.I σ,mul_assoc,Complex.I_mul_I,mul_neg,mul_one]
 have J2:(σ*(Complex.I*σ))*(-Complex.I)=σ^2:=by
  calc
   _=(σ*σ)*(Complex.I*(-Complex.I)):=by ring
   _=_:=by rw [mul_neg,Complex.I_mul_I,neg_neg,mul_one,pow_two]
 rw [J1,J2,neg_smul,sub_neg_eq_add]
 simp only [add_mul,smul_mul_assoc,mul_assoc]
theorem raw_identity(σ ψ:ℝ)(τs:M):
 raw σ ψ τs=(ar+(σ:ℂ) • n16 ψ)*w16 τs+(σ:ℂ) • n16 ψ-((σ:ℂ)^2) • ar:=
 raw_universal _ ep ar (n16 ψ) (m16 ψ) (k16 τs) E_R (E_N ψ) (E_RM ψ) (E_NM ψ)
#print axioms raw_identity
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
