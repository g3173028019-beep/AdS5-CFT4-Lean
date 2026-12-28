import AdS5CFT4.SUSY.PWMMFermionSpin
/-! Actual original gaugino Dirac spatial operator in the fuzzy
vacuum, on the genuine finite colour Clifford field. The frame
spin connection and the covariant commutator combine into
(2/R)(σ·L+3/4) after multiplication by −Γ123. Its signed
eigenvalues are obtained independently of the bosonic frequencies. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.PWMM
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.SUSY.PWMM (α gradΦ vacuum grad_vacuum)
open scoped Quaternion
def originalSpatial(R:ℝ)(q:H)(k:ℕ):Op k:=
 ∑i:Fin 3,spinOp k (Cylinder.sp i)*
 ((Complex.I*α R) • O k i+spinOp k (spin R q i))
lemma actual_vacuum_covariant(R:ℝ)(k:ℕ)(i:Fin 3)(P:Ψ k)(s:S32):
 (((Complex.I*α R) • O k i) P) s=gradΦ (vacuum R k i) (P s):=by
 rw [grad_vacuum];rfl
lemma Clifford_orientation(i:Fin 3):(-Cylinder.vol)*Cylinder.sp i=Cylinder.J i:=by
 rw [neg_mul,Cylinder.vol_comm,Cylinder.J]
lemma connection_mass_each(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(i:Fin 3):
 (-Cylinder.vol)*Cylinder.sp i*spin R q i=((1/(2*R):ℝ):ℂ) • 1:=by
 rw [actual_spin R hr hq,mul_smul_comm]
 have H:(-Cylinder.vol)*Cylinder.sp i*(Cylinder.sp i*Cylinder.vol)=1:=by
  rw [mul_assoc (-Cylinder.vol),←mul_assoc (Cylinder.sp i),Cylinder.sp_sq,one_mul,neg_mul,Cylinder.vol_sq,neg_neg]
 rw [H]
lemma source_each(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(k:ℕ)(i:Fin 3):
 spinOp k (-Cylinder.vol)*(spinOp k (Cylinder.sp i)*
 ((Complex.I*α R) • O k i+spinOp k (spin R q i)))=
 α R • (S k i*O k i)+((1/(2*R):ℝ):ℂ) • (1:Op k):=by
 rw [←mul_assoc,←spinOp_mul,mul_add]
 have G:spinOp k ((-Cylinder.vol)*Cylinder.sp i)*((Complex.I*α R) • O k i)=α R • (S k i*O k i):=by
  rw [Clifford_orientation,mul_smul_comm]
  unfold S σ
  rw [spinOp_smul,smul_mul_assoc,smul_smul,mul_comm Complex.I]
 have H:spinOp k ((-Cylinder.vol)*Cylinder.sp i)*spinOp k (spin R q i)=
    ((1/(2*R):ℝ):ℂ) • (1:Op k):=by
  rw [←spinOp_mul,connection_mass_each R hr hq,spinOp_smul,spinOp_one]
 rw [G,H]
def signedMass(R:ℝ)(k:ℕ):Op k:=α R • Tspin k+(fermionMass R:ℂ) • 1
theorem actual_original_mass(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(k:ℕ):
 spinOp k (-Cylinder.vol)*originalSpatial R q k=signedMass R k:=by
 unfold originalSpatial signedMass
 rw [Finset.mul_sum]
 simp_rw [source_each R hr hq]
 rw [Fin.sum_univ_three]
 calc
  _=α R • Tspin k+(3*((1/(2*R):ℝ):ℂ)) • (1:Op k):=by unfold Tspin;module
  _= _:=by
   have H:3*((1/(2*R):ℝ):ℂ)=(fermionMass R:ℂ):=by unfold fermionMass;push_cast;ring
   rw [H]
#print axioms actual_vacuum_covariant
#print axioms actual_original_mass
end AdS5CFT4.SUSY.IIBSpin.PWMM
