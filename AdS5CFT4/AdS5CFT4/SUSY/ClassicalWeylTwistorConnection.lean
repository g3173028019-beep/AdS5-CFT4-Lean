import AdS5CFT4.SUSY.ClassicalWeylPhysicalSpin
/-! Actual original gamma lower-index connection row,
needed to transfer the local conformal Killing spinor
equation rather than only its contracted Dirac operator. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open IIBSpin ClassicalSYM AdS5CFT4.Gauge AdS5CFT4.Moduli.CoulombDilaton
lemma phys_spin_row(v:Vec)(μ:Ix):
 physOmega v μ=(1/2:ℂ) • (gammaUp μ*physSlash v-(v μ:ℂ) • (1:M32)):=by
 have Q:gammaLo μ*physOmega v μ=gammaUp μ*spinConn (reflectV v) μ:=by
  rw [reflected_omega,Matrix.mul_smul,←Matrix.smul_mul,gammaUp]
 have P:((reflectV v μ:ℝ):ℂ) • gammaUp μ=(v μ:ℂ) • gammaLo μ:=by
  unfold reflectV gammaUp
  rw [Complex.ofReal_mul,smul_smul]
  have H:((sign μ:ℂ)^2)=1:=by exact_mod_cast sign_sq μ
  rw [show (sign μ:ℂ)*(v μ:ℂ)*(sign μ:ℂ)=(v μ:ℂ)*(sign μ:ℂ)^2 by ring,H,mul_one]
 calc
  physOmega v μ=gammaUp μ*(gammaLo μ*physOmega v μ):=by rw [←mul_assoc,up_lo,one_mul]
  _=gammaUp μ*((1/2:ℂ) • (physSlash v-(v μ:ℂ) • gammaLo μ)):=by
    rw [Q,actual_spin_row,reflected_slash,P]
  _=_:=by rw [Matrix.mul_smul,mul_sub,Matrix.mul_smul,up_lo]
def gammaLowerS(μ:Ix):SpinMat Smooth:=w μ • smoothGamma μ
lemma gammaLowerS_read(x:Point)(μ:Ix):evalSpin x (gammaLowerS μ)=gammaUp μ:=by
 rw [gammaLowerS,eval_spin_smul,actual_weight_read,eval_spinGamma,gammaUp]
theorem actual_smooth_spin_row(u:Smooth)(T:Scalar4)(H:RealRead u T)(μ:Ix):
 spinConnS u μ=lconst (1/2:ℂ) • (gammaLowerS μ*slashS u-v u μ • (1:SpinMat Smooth)):=by
 apply Matrix.ext
 intro i j
 ext x
 have E:evalSpin x (spinConnS u μ)=
   evalSpin x (lconst (1/2:ℂ) • (gammaLowerS μ*slashS u-v u μ • (1:SpinMat Smooth))):=by
  simp only [actual_smooth_omega_read u T H,eval_spin_smul,eval_constant,map_sub,map_mul,gammaLowerS_read,
    actual_smooth_slash_read u T H,actual_v_read u T H,map_one,phys_spin_row]
 exact congrFun (congrFun E i) j
theorem actual_gamma_inverse(μ:Ix):smoothGamma μ*gammaLowerS μ=1:=by
 have Q:gammaLo μ*gammaUp μ=1:=by
  rw [gammaUp,Matrix.mul_smul,gammaSq,smul_smul,←pow_two]
  have H:((sign μ:ℂ)^2)=1:=by exact_mod_cast sign_sq μ
  rw [H,one_smul]
 apply Matrix.ext
 intro i j
 ext x
 have E:evalSpin x (smoothGamma μ*gammaLowerS μ)=evalSpin x (1:SpinMat Smooth):=by
  simp only [map_mul,eval_spinGamma,gammaLowerS_read,map_one,Q]
 exact congrFun (congrFun E i) j
#print axioms phys_spin_row
#print axioms actual_smooth_spin_row
#print axioms actual_gamma_inverse
end AdS5CFT4.SUSY.ClassicalWeyl
