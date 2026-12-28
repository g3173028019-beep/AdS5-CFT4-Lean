import AdS5CFT4.SUSY.PPWaveKSEClock
/-! Source product read, independent of the measured null-time derivative. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon Real
lemma clock_source(lam t:ℝ)(v:V32):
 clock lam t v=((((Real.cos (lam*t):ℝ):ℂ) • (1:M32)+((Real.sin (lam*t):ℝ):ℂ) • JA)*
  (((Real.cos (lam*t):ℝ):ℂ) • (1:M32)+((Real.sin (lam*t):ℝ):ℂ) • JS))*ᵥ v:=by
 unfold clock Jsum Jprod
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,mul_one,one_mul,
   Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,smul_add,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 module
#print axioms clock_source
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
