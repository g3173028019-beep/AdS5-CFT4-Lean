import AdS5CFT4.SUSY.MassiveRestFock
import AdS5CFT4.SUSY.ScalarRotation
import AdS5CFT4.Moduli.StretchedString
/-! Actual Coulomb-branch single-root chiral R-symmetry matrix.
The physical central-charge identification Z=q·pack(displacement)
is an explicit input; the equality of its two skew magnitudes
follows from the already proved real six Clifford identity,
not from a postulated half-BPS state. Given a unitary skew frame
with nonnegative normal-form entries both equal the actual
Coulomb W mass (for unit electric charge). -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open AdS5CFT4.SUSY.Scalar AdS5CFT4.Moduli
open Matrix Real
open scoped Matrix
def groupSix(d:RealSix):Three:=
 ![⟨d 0,d 1⟩,⟨d 2,d 3⟩,⟨d 4,d 5⟩]
theorem groupSix_metric(d:RealSix):metric (groupSix d) (groupSix d)=massSq d:=by
 norm_num [groupSix,metric,massSq,Fin.sum_univ_succ,Complex.star_def,Complex.mul_re] <;>ring
theorem pack_norm(x:Three):pack x*(pack x)ᴴ=(metric x x:ℂ) • (1:FourByFour):=by
 have H:=yukawa_clifford x x
 apply Matrix.ext;intro i j
 have E:=congrArg (fun X:FourByFour=>X i j) H
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at E ⊢
 linear_combination E/2
def rootCharge(q:ℂ)(d:RealSix):FourByFour:=q • pack (groupSix d)
theorem rootCharge_norm(q:ℂ)(d:RealSix):
 rootCharge q d*(rootCharge q d)ᴴ=((Complex.normSq q*massSq d:ℝ):ℂ) • (1:FourByFour):=by
 have Q:q*star q=(Complex.normSq q:ℂ):=by
  rw [mul_comm];exact (Complex.normSq_eq_conj_mul_self (z:=q)).symm
 unfold rootCharge
 rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pack_norm,groupSix_metric,Q,smul_smul]
 push_cast
 rfl
def skewForm(z:Two→ℝ):FourByFour:=
 !![0,(z 0:ℂ),0,0; -(z 0:ℂ),0,0,0; 0,0,0,(z 1:ℂ); 0,0,-(z 1:ℂ),0]
theorem normalForm_norm0(z:Two→ℝ):
 (skewForm z*(skewForm z)ᴴ) 0 0=(z 0:ℂ)^2:=by
 norm_num [skewForm,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_four,pow_two]
theorem normalForm_norm1(z:Two→ℝ):
 (skewForm z*(skewForm z)ᴴ) 2 2=(z 1:ℂ)^2:=by
 norm_num [skewForm,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_four,pow_two]
theorem rootCharge_transformed(q:ℂ)(d:RealSix)(U:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ):
 transform U (rootCharge q d)*(transform U (rootCharge q d))ᴴ=
 ((Complex.normSq q*massSq d:ℝ):ℂ) • (1:FourByFour):=by
 have hT:U.transpose*U.transposeᴴ=1:=Matrix.mem_unitaryGroup_iff.mp (Matrix.transpose_mem_unitaryGroup_iff.mpr hu)
 have hU:U*Uᴴ=1:=Matrix.mem_unitaryGroup_iff.mp hu
 unfold transform
 simp only [Matrix.conjTranspose_mul]
 calc _=(U*(rootCharge q d*(U.transpose*U.transposeᴴ)*(rootCharge q d)ᴴ))*Uᴴ:=by simp [mul_assoc]
      _=_:=by rw [hT,mul_one,rootCharge_norm,Matrix.mul_smul,mul_one,Matrix.smul_mul,hU]
theorem equal_root_magnitudes(q:ℂ)(d:RealSix)(U:FourByFour)(hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)
 (z:Two→ℝ)(hz:∀i,0≤z i)(form:transform U (rootCharge q d)=skewForm z):
 ∀i,z i=Real.sqrt (Complex.normSq q*massSq d):=by
 have E:=rootCharge_transformed q d U hu
 rw [form] at E
 have E0:=congrArg (fun X:FourByFour=>X 0 0) E
 have E1:=congrArg (fun X:FourByFour=>X 2 2) E
 rw [normalForm_norm0] at E0
 rw [normalForm_norm1] at E1
 simp only [Matrix.smul_apply,Matrix.one_apply,if_true,smul_eq_mul,mul_one] at E0 E1
 have F0:(z 0)^2=Complex.normSq q*massSq d:=by exact_mod_cast E0
 have F1:(z 1)^2=Complex.normSq q*massSq d:=by exact_mod_cast E1
 intro i;fin_cases i
 · rw [←F0,sqrt_sq (hz 0)];rfl
 · rw [←F1,sqrt_sq (hz 1)];rfl
theorem W_same_magnitudes{N:ℕ}(x:Positions N)(a b:Fin N)(U:FourByFour)
 (hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)(z:Two→ℝ)(hz:∀i,0≤z i)
 (form:transform U (rootCharge 1 (displacement x a b))=skewForm z):
 ∀i,z i=Real.sqrt (massSq (displacement x a b)):=by
 simpa using equal_root_magnitudes 1 (displacement x a b) U hu z hz form
theorem W_string_short{N:ℕ}{α:ℝ}(hα:0<α)(x:Positions N)(a b:Fin N)(U:FourByFour)
 (hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)(z:Two→ℝ)(hz:∀i,0≤z i)
 (form:transform U (rootCharge 1 (displacement x a b))=skewForm z)
 (hp:0<Real.sqrt (massSq (displacement x a b))):
 let M:=Real.sqrt (massSq (displacement x a b))
 stringTension α*‖branePosition α (x b)-branePosition α (x a)‖=M∧
 (∀i,z i=M)∧Module.finrank ℂ (MassiveFock M z)=16:=by
 dsimp only
 have E:=W_same_magnitudes x a b U hu z hz form
 exact ⟨open_string_mass hα x a b,E,half_multiplet hp z E⟩
#print axioms groupSix_metric
#print axioms rootCharge_norm
#print axioms equal_root_magnitudes
#print axioms W_string_short
end AdS5CFT4.SUSY.MassiveRest
