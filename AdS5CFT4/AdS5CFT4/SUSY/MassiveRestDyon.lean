import AdS5CFT4.SUSY.MassiveRestScalarCharge
import AdS5CFT4.Moduli.SU2MonopoleReducedDyon
/-! Selected classical Julia–Zee/one magnetic unit, zero axion.
Use the independently integrated reduced dyon mass and actual
string tension rather than assuming its equality to a BPS bound.
The central charge assignment for one aligned scalar is explicit
physical input. This does not assert existence of arbitrary
finite-rank nonAbelian quantum dyons or their bound states. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open AdS5CFT4.Moduli AdS5CFT4.Moduli.SU2Monopole AdS5CFT4.SUSY.Scalar
open Matrix Real
def dyonCharge(p:ℤ)(gs:ℝ):ℂ:=⟨p,1/gs⟩
def alignedScalar(v:ℝ):RealSix:=![v,0,0,0,0,0]
lemma dyonCharge_norm(p:ℤ)(gs:ℝ):Complex.normSq (dyonCharge p gs)=(p:ℝ)^2+(1/gs)^2:=by
 simp [dyonCharge,Complex.normSq_apply,pow_two]
lemma alignedScalar_norm(v:ℝ):massSq (alignedScalar v)=v^2:=by
 norm_num [massSq,alignedScalar,Fin.sum_univ_succ]
lemma actual_dyon_central_length{v gs:ℝ}(vp:0<v)(gp:0<gs)(p:ℤ):
 Real.sqrt (Complex.normSq (dyonCharge p gs)*massSq (alignedScalar v))=
 v*Real.sqrt ((p:ℝ)^2+(1/gs)^2):=by
 rw [dyonCharge_norm,alignedScalar_norm,Real.sqrt_mul (by positivity),Real.sqrt_sq vp.le]
 ring
theorem dyon_mass_equal_central{v gs α:ℝ}(vp:0<v)(gp:0<gs)(ap:0<α)(p:ℤ):
 dyonMass v (cCharge (4*π*gs) p) (sCharge (4*π*gs) p) (4*π*gs)=
 Real.sqrt (Complex.normSq (dyonCharge p gs)*massSq (alignedScalar v)):=by
 have H:=reduced_dyon_quantized_mass vp gp ap p
 dsimp only at H
 rw [H,actual_dyon_central_length vp gp p]
 have E:stringFactorSq p (-1) 0 (1/gs)=(p:ℝ)^2+(1/gs)^2:=by
  unfold stringFactorSq
  norm_num
 rw [E]
 unfold stringTension
 field_simp [(stringScale_pos ap).ne']
theorem dyon_short{v gs α:ℝ}(vp:0<v)(gp:0<gs)(ap:0<α)(p:ℤ)(U:FourByFour)
 (hu:U∈Matrix.unitaryGroup (Fin 4) ℂ)(z:Two→ℝ)(hz:∀i,0≤z i)
 (form:transform U (rootCharge (dyonCharge p gs) (alignedScalar v))=skewForm z):
 let M:=Real.sqrt (Complex.normSq (dyonCharge p gs)*massSq (alignedScalar v))
 dyonMass v (cCharge (4*π*gs) p) (sCharge (4*π*gs) p) (4*π*gs)=M∧
 (∀i,z i=M)∧Module.finrank ℂ (MassiveFock M z)=16:=by
 dsimp only
 have H:=equal_root_magnitudes (dyonCharge p gs) (alignedScalar v) U hu z hz form
 have P:0<Real.sqrt (Complex.normSq (dyonCharge p gs)*massSq (alignedScalar v)):=by
  rw [actual_dyon_central_length vp gp p]
  have K:0<(1/gs)^2:=sq_pos_of_pos (one_div_pos.mpr gp)
  positivity
 exact ⟨dyon_mass_equal_central vp gp ap p,H,half_multiplet P z H⟩
#print axioms actual_dyon_central_length
#print axioms dyon_mass_equal_central
#print axioms dyon_short
end AdS5CFT4.SUSY.MassiveRest
