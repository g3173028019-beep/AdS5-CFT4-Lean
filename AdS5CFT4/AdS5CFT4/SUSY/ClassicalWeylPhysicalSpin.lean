import AdS5CFT4.SUSY.ClassicalWeylSpinContract
import AdS5CFT4.SUSY.ClassicalWeylRealGeometry
import AdS5CFT4.SUSY.ClassicalSYMFermionPair
/-! Match the genuine conformal spin connection to the original
SYM kinetic-gamma convention and smooth coefficient chart.
The earlier geometric proof used gammaLo=g10; the original
SYM kinetic term instead contracts g10 with a lower derivative.
Raise/lower both signs explicitly, rather than silently changing
the original time gamma. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open IIBSpin ClassicalSYM AdS5CFT4.Gauge AdS5CFT4.Moduli.CoulombDilaton
def reflectV(v:Vec):Vec:=fun i=>sign i*v i
def physOmega(v:Vec)(μ:Ix):M32:=
 (1/4:ℂ) • ∑i:Ix,∑j:Ix,(omega v μ i j:ℂ) • (gammaLo i*gammaLo j)
def physSlash(v:Vec):M32:=∑i:Ix,(v i:ℂ) • gammaLo i
lemma reflected_slash(v:Vec):slashU (reflectV v)=physSlash v:=by
 unfold slashU reflectV physSlash gammaUp
 apply Finset.sum_congr rfl
 intro i _
 simp only [Complex.ofReal_mul,smul_smul]
 have H:((sign i:ℂ)^2)=1:=by exact_mod_cast sign_sq i
 rw [show (sign i:ℂ)*(v i:ℂ)*(sign i:ℂ)=(v i:ℂ)*(sign i:ℂ)^2 by ring,H,mul_one]
lemma reflected_omega(v:Vec)(μ:Ix):physOmega v μ=(sign μ:ℂ) • spinConn (reflectV v) μ:=by
 unfold physOmega spinConn reflectV gammaUp omega
 fin_cases μ <;>
  norm_num [flat,δ,sign,Fin.sum_univ_succ,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_add,smul_sub] <;>module
theorem actual_phys_spin_contract(v:Vec):
 (∑μ:Ix,gammaLo μ*physOmega v μ)=(3/2:ℂ) • physSlash v:=by
 simp_rw [reflected_omega,Matrix.mul_smul,←Matrix.smul_mul]
 change (∑μ:Ix,gammaUp μ*spinConn (reflectV v) μ)=_
 rw [actual_spin_contract,reflected_slash]
def lconst(z:ℂ):Smooth:=algebraMap ℂ Smooth z
def smoothGamma(μ:Ix):SpinMat Smooth:=spinGamma Smooth (physIdx μ)
def smoothOmega(u:Smooth)(μ i j:Ix):Smooth:=
 lconst (flat i μ:ℂ)*v u j-lconst (flat j μ:ℂ)*v u i
def spinConnS(u:Smooth)(μ:Ix):SpinMat Smooth:=
 lconst (1/4:ℂ) • ∑i:Ix,∑j:Ix,smoothOmega u μ i j • (smoothGamma i*smoothGamma j)
def slashS(u:Smooth):SpinMat Smooth:=∑i:Ix,v u i • smoothGamma i
def evalSpin(x:Point):SpinMat Smooth→+*M32:=(ev x).mapMatrix
lemma eval_spin_smul(x:Point)(f:Smooth)(M:SpinMat Smooth):
 evalSpin x (f • M)=ev x f • evalSpin x M:=by
 apply Matrix.ext
 intro i j
 exact map_mul (ev x) _ _
lemma eval_spinGamma(x:Point)(μ:Ix):evalSpin x (smoothGamma μ)=gammaLo μ:=by
 apply Matrix.ext
 intro i j
 rfl
lemma eval_constant(x:Point)(z:ℂ):ev x (lconst z)=z:=rfl
lemma eval_omega(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point)(μ i j:Ix):
 ev x (smoothOmega u μ i j)=(omega (T.d x) μ i j:ℂ):=by
 simp [smoothOmega,omega,eval_constant,actual_v_read u T H]
theorem actual_smooth_omega_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point)(μ:Ix):
 evalSpin x (spinConnS u μ)=physOmega (T.d x) μ:=by
 unfold spinConnS physOmega
 simp only [eval_spin_smul,eval_constant,map_sum,map_mul,eval_omega u T H,eval_spinGamma]
theorem actual_smooth_slash_read(u:Smooth)(T:Scalar4)(H:RealRead u T)(x:Point):
 evalSpin x (slashS u)=physSlash (T.d x):=by
 unfold slashS physSlash
 simp only [map_sum,eval_spin_smul,actual_v_read u T H,eval_spinGamma]
/-- Actual original gamma used in the SYM Dirac kinetic
operator, with the physical conformal spin connection
read under the true scalar derivative chart. -/
theorem actual_smooth_spin_contract(u:Smooth)(T:Scalar4)(H:RealRead u T):
 (∑μ:Ix,smoothGamma μ*spinConnS u μ)=lconst (3/2:ℂ) • slashS u:=by
 apply Matrix.ext
 intro i j
 ext x
 have E:evalSpin x (∑μ:Ix,smoothGamma μ*spinConnS u μ)=
   evalSpin x (lconst (3/2:ℂ) • slashS u):=by
  simp only [map_sum,map_mul,eval_spinGamma,actual_smooth_omega_read u T H,eval_spin_smul,eval_constant,
    actual_smooth_slash_read u T H,actual_phys_spin_contract]
 exact congrFun (congrFun E i) j
#print axioms actual_phys_spin_contract
#print axioms actual_smooth_omega_read
#print axioms actual_smooth_spin_contract
end AdS5CFT4.SUSY.ClassicalWeyl
