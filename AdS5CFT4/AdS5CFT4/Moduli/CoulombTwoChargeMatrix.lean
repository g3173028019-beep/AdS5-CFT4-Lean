import AdS5CFT4.SUSY.MassiveRestScalarCharge
import AdS5CFT4.Moduli.CoulombStaticScalarCharge
/-! Genuine two independent electric/magnetic six-vectors in the
actual SU(4) alternating central-charge matrix. Identification of
central components by Cartan flux is the physical input; the full
quadratic spectral identity uses the proved six-Clifford contraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCharge
open SUSY.Scalar SUSY.MassiveRest StaticForce Matrix Finset
open scoped Matrix BigOperators

def rho(d:RealSix):FourByFour:=pack (groupSix d)
theorem rho_metric(d e:RealSix):metric (groupSix d) (groupSix e)=dot d e:=by
  norm_num [groupSix,metric,dot,Complex.star_def,Complex.mul_re,Fin.sum_univ_succ]
  ring

theorem rho_norm(d:RealSix):rho d*(rho d)ᴴ=(massSq d:ℂ)•(1:FourByFour):=by
  exact (pack_norm (groupSix d)).trans (by rw [groupSix_metric])

theorem rho_skew(d:RealSix):(rho d).transpose= -rho d:=(pack_reality _).1

theorem rho_conj_skew(d:RealSix):((rho d)ᴴ).transpose= -(rho d)ᴴ:=by
  ext a b
  have E:=congrArg (fun A:FourByFour=>A a b) (rho_skew d)
  simp only [Matrix.transpose_apply,Matrix.neg_apply] at E
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,Matrix.neg_apply]
  rw [E,star_neg,neg_neg]

theorem rho_right_norm(d:RealSix):(rho d)ᴴ*rho d=(massSq d:ℂ)•(1:FourByFour):=by
  have H:=congrArg Matrix.transpose (rho_norm d)
  simp only [Matrix.transpose_mul,rho_skew,rho_conj_skew,neg_mul_neg,
    Matrix.transpose_smul,Matrix.transpose_one] at H
  exact H

def A(d e:RealSix):FourByFour:=rho d*(rho e)ᴴ
def B(d e:RealSix):FourByFour:=rho e*(rho d)ᴴ

theorem contraction(d e:RealSix):A d e+B d e=(2*(dot d e:ℂ))•(1:FourByFour):=by
  rw [←rho_metric]
  exact yukawa_clifford _ _

def massSum(d e:RealSix):ℝ:=massSq d+massSq e
def D(d e:RealSix):ℝ:=massSq d*massSq e-dot d e^2

theorem AB(d e:RealSix):A d e*B d e=((massSq d*massSq e:ℝ):ℂ)•(1:FourByFour):=by
  unfold A B
  calc
    _=rho d*((rho e)ᴴ*rho e)*(rho d)ᴴ:=by simp [mul_assoc]
    _=_:=by rw [rho_right_norm,Matrix.mul_smul,mul_one,Matrix.smul_mul,rho_norm,smul_smul]
            push_cast;rw [mul_comm]

theorem BA(d e:RealSix):B d e*A d e=((massSq d*massSq e:ℝ):ℂ)•(1:FourByFour):=by
  have E:=AB e d
  simpa [A,B,mul_comm] using E

def charge(d e:RealSix):FourByFour:=rho d+Complex.I•rho e
def centered(d e:RealSix):FourByFour:=Complex.I•(B d e-A d e)

theorem charge_expansion(P Q:FourByFour):
    (P+Complex.I•Q)*(P+Complex.I•Q)ᴴ=
    P*Pᴴ+Q*Qᴴ+Complex.I•(Q*Pᴴ-P*Qᴴ):=by
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_I,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [show -Complex.I*Complex.I=1 by rw [neg_mul,←pow_two,Complex.I_sq,neg_neg]]
  simp only [one_smul,neg_smul,smul_sub]
  abel

theorem charge_gram(d e:RealSix):charge d e*(charge d e)ᴴ=
    (massSum d e:ℂ)•(1:FourByFour)+centered d e:=by
  unfold charge centered massSum A B
  rw [charge_expansion,rho_norm,rho_norm,←add_smul,Complex.ofReal_add]

theorem centered_square(d e:RealSix):centered d e*centered d e=
    (4*(D d e:ℂ))•(1:FourByFour):=by
  have sumE:(A d e+B d e)*(A d e+B d e)=
      (4*(dot d e:ℂ)^2)•(1:FourByFour):=by
    rw [contraction,Matrix.smul_mul,Matrix.mul_smul,mul_one,smul_smul]
    congr 1;ring
  have sqE:(B d e-A d e)*(B d e-A d e)=
      (A d e+B d e)*(A d e+B d e)-2 • (A d e*B d e+B d e*A d e):=by
    noncomm_ring
  unfold centered D
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←pow_two,Complex.I_sq,
    sqE,sumE,AB,BA]
  ext i j; simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,two_smul]
  ring

theorem rho_trace_pair(d e:RealSix):(A d e).trace=(4*(dot d e:ℂ)):=by
  unfold A rho
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_four]
  apply Complex.ext <;>
    simp [pack,groupSix,dot,Complex.star_def,Complex.mul_re,Complex.mul_im,Fin.sum_univ_succ] <;>ring

theorem centered_trace(d e:RealSix):(centered d e).trace=0:=by
  unfold centered
  rw [Matrix.trace_smul,Matrix.trace_sub,show B d e=A e d by rfl,rho_trace_pair,rho_trace_pair]
  have S:dot e d=dot d e:=by unfold dot;apply sum_congr rfl;intro i _;ring
  rw [S,sub_self,smul_zero]

#print axioms charge_gram
#print axioms centered_square
#print axioms centered_trace
end AdS5CFT4.Moduli.TwoCharge
