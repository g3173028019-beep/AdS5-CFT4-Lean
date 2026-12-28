import AdS5CFT4.SUSY.SchurGiantProjectionAlgebra
import AdS5CFT4.SUSY.TwistSpatialWeights
/-! True angular dependence of the spherical giant's fixed complex
plane. The κ condition does not follow merely from having the same
rank for all φ: the literal spinor projector is independent of φ
and of the wrapped S3 coordinate in the extrinsic trivialization. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin SpatialTwist
def planeN(φ:ℝ):SV:=scalarPos (cos φ) (sin φ) (axis 0) (axis 1)
def planeP(φ:ℝ):SV:=thetaVec (cos φ) (sin φ) (axis 0) (axis 1)
lemma axis0_unit:SphereSpin.inner (axis 0) (axis 0)=1:=by rw [inner_axis_left];simp [axis]
lemma axis1_unit:SphereSpin.inner (axis 1) (axis 1)=1:=by rw [inner_axis_left];simp [axis]
lemma axis01_orth:SphereSpin.inner (axis 0) (axis 1)=0:=by rw [inner_axis_left];norm_num [axis]
lemma planeN_unit(φ:ℝ):SphereSpin.inner (planeN φ) (planeN φ)=1:=
 position_unit _ _ _ _ (by simpa [add_comm] using Real.sin_sq_add_cos_sq φ) axis0_unit axis1_unit axis01_orth
lemma planeP_unit(φ:ℝ):SphereSpin.inner (planeP φ) (planeP φ)=1:=
 theta_unit _ _ _ _ (by simpa [add_comm] using Real.sin_sq_add_cos_sq φ) axis0_unit axis1_unit axis01_orth
lemma planeNP_orth(φ:ℝ):SphereSpin.inner (planeN φ) (planeP φ)=0:=
 theta_tangent _ _ _ _ axis0_unit axis1_unit axis01_orth
lemma planeN_orth(φ:ℝ)(m:SV)(h0:SphereSpin.inner (axis 0) m=0)(h1:SphereSpin.inner (axis 1) m=0):
 SphereSpin.inner (planeN φ) m=0:=by
 unfold planeN scalarPos
 rw [inn_add_left,inn_smul_left,inn_smul_left,h0,h1,mul_zero,mul_zero,add_zero]
lemma planeP_orth(φ:ℝ)(m:SV)(h0:SphereSpin.inner (axis 0) m=0)(h1:SphereSpin.inner (axis 1) m=0):
 SphereSpin.inner (planeP φ) m=0:=by
 unfold planeP thetaVec
 rw [inn_add_left,inn_smul_left,inn_smul_left,h0,h1,mul_zero,mul_zero,add_zero]
def giantPlaneAt(φ:ℝ)(m:SV)(hm:SphereSpin.inner m m=1)
 (h0:SphereSpin.inner (axis 0) m=0)(h1:SphereSpin.inner (axis 1) m=0):GiantPlane where
 n:=planeN φ
 p:=planeP φ
 m:=m
 hn:=planeN_unit φ
 hp:=planeP_unit φ
 hm:=hm
 hnp:=planeNP_orth φ
 hnm:=planeN_orth φ m h0 h1
 hpm:=planeP_orth φ m h0 h1
theorem plane_pair_constant(φ:ℝ):pairSlash (planeP φ) (planeN φ)= -(rB 0):=by
 rw [pairSlash_anti _ _ (planeNP_orth φ)]
 have E:pairSlash (planeN φ) (planeP φ)=pairSlash (axis 0) (axis 1):=by
  exact congrArg upper (unit_normal_theta_cliff _ _ _ _ (by simpa [add_comm] using Real.sin_sq_add_cos_sq φ) axis0_unit axis1_unit axis01_orth)
 rw [E]
 unfold pairSlash
 rw [slash_axis,slash_axis]
 rfl
def giantConstantA:M16:=(-(rB 0))⊗ₖ gLower 0
theorem planeA_constant(φ:ℝ)(m:SV)(hm:SphereSpin.inner m m=1)
 (h0:SphereSpin.inner (axis 0) m=0)(h1:SphereSpin.inner (axis 1) m=0):
 planeA (giantPlaneAt φ m hm h0 h1)=giantConstantA:=by
 change pairSlash (planeP φ) (planeN φ)⊗ₖ gLower 0=_
 rw [plane_pair_constant];rfl
theorem giant_gate_constant_seed(φ:ℝ)(m:SV)(hm:SphereSpin.inner m m=1)
 (h0:SphereSpin.inner (axis 0) m=0)(h1:SphereSpin.inner (axis 1) m=0)
 (c s:ℝ)(v:V16):
 giantGate (giantPlaneAt φ m hm h0 h1) c s *ᵥ v=v↔giantConstantA *ᵥ v= -v:=by
 rw [giant_projection_exact,planeA_constant]
lemma giant_planeN_derivative(φ:ℝ)(i:Fin 6):
 HasDerivAt (fun t:ℝ=>planeN t i) (planeP φ i) φ:=by
 unfold planeN planeP scalarPos thetaVec
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 have C:HasDerivAt (fun t:ℝ=>(cos t:ℂ)) (-(sin φ:ℂ)) φ:=(hasDerivAt_cos φ).ofReal_comp
 have S:HasDerivAt (fun t:ℝ=>(sin t:ℂ)) (cos φ:ℂ) φ:=(hasDerivAt_sin φ).ofReal_comp
 exact (C.mul_const (axis 0 i)).add (S.mul_const (axis 1 i))
#print axioms plane_pair_constant
#print axioms giant_gate_constant_seed
#print axioms giant_planeN_derivative
end AdS5CFT4.SUSY.IIBSpin
