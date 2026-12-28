import AdS5CFT4.SUSY.ClassicalWeylTwistorConnection
import AdS5CFT4.SUSY.ClassicalWeylFullAction
/-! True local conformal Killing (twistor) spinor transfer:
epsilon'=exp(u/2)epsilon in the original Lorentz conformal
coframe. The actual connection row and Dirac contraction
cancel the additional log-gradient terms in the full
uncontracted twistor equation. This is a local geometric
transfer, not construction of all curved quantum SYM. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open IIBSpin AdS5CFT4.Gauge AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Moduli.LandauW
abbrev SpinField:=S32→Smooth
def rootScale(u:Smooth):Smooth:=expS (lconst (1/2:ℂ)*u)
def rootScaleInv(u:Smooth):Smooth:=expS (lconst (-(1/2:ℂ))*u)
lemma actual_rootInv(u:Smooth):rootScaleInv u*rootScale u=1:=by
 ext x
 change Complex.exp (-(1/2:ℂ)*u.val x)*Complex.exp ((1/2:ℂ)*u.val x)=1
 rw [←Complex.exp_add,show -(1/2:ℂ)*u.val x+(1/2:ℂ)*u.val x=0 by ring,Complex.exp_zero]
lemma root_deriv(u:Smooth)(μ:Ix):
 continuum.partialD μ (rootScale u)=rootScale u*lconst (1/2:ℂ)*v u μ:=by
 unfold rootScale lconst v
 rw [actual_exp_deriv,continuum.leibniz,d_constant,zero_mul,zero_add]
 ring
def dSpin(ε:SpinField)(μ:Ix):SpinField:=fun s=>continuum.partialD μ (ε s)
lemma dSpin_product(ε:SpinField)(f:Smooth)(μ:Ix):
 dSpin (f • ε) μ=continuum.partialD μ f • ε+f • dSpin ε μ:=by
 funext s
 exact continuum.leibniz μ f (ε s)
def covSpin(u:Smooth)(ε:SpinField)(μ:Ix):SpinField:=dSpin ε μ+spinConnS u μ *ᵥ ε
def flatSlash(ε:SpinField):SpinField:=∑μ:Ix,smoothGamma μ *ᵥ dSpin ε μ
def covSlash(u:Smooth)(ε:SpinField):SpinField:=∑μ:Ix,smoothGamma μ *ᵥ covSpin u ε μ
def physicalSlash(u:Smooth)(ε:SpinField):SpinField:=b u • covSlash u ε
def twistorFlat(ε:SpinField)(μ:Ix):SpinField:=
 dSpin ε μ-lconst (1/4:ℂ) • (gammaLowerS μ *ᵥ flatSlash ε)
def twistorCurved(u:Smooth)(ε:SpinField)(μ:Ix):SpinField:=
 covSpin u ε μ-lconst (1/4:ℂ) • ((a u • gammaLowerS μ) *ᵥ physicalSlash u ε)
lemma twistor_metric_factors(u:Smooth)(ε:SpinField)(μ:Ix):
 twistorCurved u ε μ=covSpin u ε μ-lconst (1/4:ℂ) • (gammaLowerS μ *ᵥ covSlash u ε):=by
 unfold twistorCurved physicalSlash
 simp only [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul]
 rw [ba,mul_one]
theorem actual_covSpin_transfer(u:Smooth)(T:Scalar4)(H:RealRead u T)(ε:SpinField)(μ:Ix):
 covSpin u (rootScale u • ε) μ=
 rootScale u • (dSpin ε μ+lconst (1/2:ℂ) • (gammaLowerS μ *ᵥ (slashS u *ᵥ ε))):=by
 unfold covSpin
 rw [dSpin_product,root_deriv,Matrix.mulVec_smul,actual_smooth_spin_row u T H,
  Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 module
lemma half_four:(4:Smooth)*lconst (1/2:ℂ)=2:=by
 unfold lconst
 rw [←map_ofNat (algebraMap ℂ Smooth) 4,←map_mul]
 norm_num <;> exact map_ofNat (algebraMap ℂ Smooth) 2
lemma quarter_two:lconst (1/4:ℂ)*(2:Smooth)=lconst (1/2:ℂ):=by
 unfold lconst
 rw [←map_ofNat (algebraMap ℂ Smooth) 2,←map_mul]
 norm_num
theorem actual_covSlash_transfer(u:Smooth)(T:Scalar4)(H:RealRead u T)(ε:SpinField):
 covSlash u (rootScale u • ε)=rootScale u • (flatSlash ε+(2:Smooth) • (slashS u *ᵥ ε)):=by
 unfold covSlash flatSlash
 simp_rw [actual_covSpin_transfer u T H]
 simp only [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec]
 rw [←Finset.smul_sum,Finset.sum_add_distrib]
 simp_rw [←mul_assoc,actual_gamma_inverse,one_mul]
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul Smooth,smul_smul]
 simp only [Nat.cast_ofNat,half_four]
theorem actual_twistor_transfer(u:Smooth)(T:Scalar4)(H:RealRead u T)(ε:SpinField)(μ:Ix):
 twistorCurved u (rootScale u • ε) μ=rootScale u • twistorFlat ε μ:=by
 rw [twistor_metric_factors,actual_covSpin_transfer u T H,actual_covSlash_transfer u T H]
 unfold twistorFlat
 simp only [Matrix.mulVec_smul,Matrix.mulVec_add]
 calc
  _=rootScale u • (dSpin ε μ-lconst (1/4:ℂ) • (gammaLowerS μ *ᵥ flatSlash ε)+
     (lconst (1/2:ℂ)-lconst (1/4:ℂ)*(2:Smooth)) • (gammaLowerS μ *ᵥ (slashS u *ᵥ ε))):=by module
  _=_:=by rw [quarter_two,sub_self,zero_smul,add_zero]
/-- All local twistor equations equivalent under the actual
invertible rescaling. Does not assert every curved manifold is
conformally flat or that all spinors globally extend. -/
theorem actual_twistor_iff(u:Smooth)(T:Scalar4)(H:RealRead u T)(ε:SpinField):
 (∀μ,twistorCurved u (rootScale u • ε) μ=0)↔(∀μ,twistorFlat ε μ=0):=by
 constructor
 · intro J μ
   have A:=J μ
   rw [actual_twistor_transfer u T H] at A
   have E:=congrArg (fun ε:SpinField=>rootScaleInv u • ε) A
   rw [smul_smul,actual_rootInv,one_smul,smul_zero] at E
   exact E
 · intro J μ
   rw [actual_twistor_transfer u T H,J μ,smul_zero]
#print axioms actual_covSpin_transfer
#print axioms actual_covSlash_transfer
#print axioms actual_twistor_transfer
#print axioms actual_twistor_iff
end AdS5CFT4.SUSY.ClassicalWeyl
