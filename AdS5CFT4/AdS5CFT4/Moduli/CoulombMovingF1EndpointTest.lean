import AdS5CFT4.Moduli.CoulombMovingF1Quadratic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual compactly supported continuous shape test with smooth
interior derivative, supported at affine radial distances [ε,2ε].
No self-adjoint spectral completeness assumption is needed for the
quadratic-form quotient on these regular interior tests. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingF1
open Real Set Filter MeasureTheory
open scoped Topology Interval

def shape(t:ℝ):ℝ:=t^2*(1-t)^2
def shapeJet(t:ℝ):ℝ:=2*t*(1-t)*(1-2*t)
def scaledProfile(ε r:ℝ):ℝ:=shape (max 0 (min 1 ((r-ε)/ε)))
def scaledJet(ε r:ℝ):ℝ:=shapeJet ((r-ε)/ε)/ε

theorem shape_hasDeriv(t:ℝ):HasDerivAt shape (shapeJet t) t:=by
  have H:=((hasDerivAt_pow 2 t).mul (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow 2))
  apply H.congr_deriv
  unfold shapeJet
  simp;ring

theorem profile_inside {ε r:ℝ}(ep:0<ε)(hr:r∈Icc ε (2*ε)):
    scaledProfile ε r=shape ((r-ε)/ε):=by
  unfold scaledProfile
  rw [min_eq_right ((div_le_one ep).mpr (by linarith [hr.2])),
    max_eq_right (div_nonneg (sub_nonneg.mpr hr.1) ep.le)]

theorem profile_left {ε r:ℝ}(ep:0<ε)(hr:r≤ε):scaledProfile ε r=0:=by
  unfold scaledProfile
  rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) ep.le))]
  simp [shape]

theorem profile_right {ε r:ℝ}(ep:0<ε)(hr:2*ε≤r):scaledProfile ε r=0:=by
  unfold scaledProfile
  have E:1≤(r-ε)/ε:=(le_div_iff₀ ep).mpr (by linarith)
  rw [min_eq_left E,max_eq_right zero_le_one]
  simp [shape]

theorem profile_cont(ε:ℝ):Continuous (scaledProfile ε):=by
  unfold scaledProfile shape
  fun_prop

theorem actual_profile_jet {ε r:ℝ}(ep:0<ε)(hr:r∈Ioo ε (2*ε)):
    HasDerivAt (scaledProfile ε) (scaledJet ε r) r:=by
  have J:=((shape_hasDeriv ((r-ε)/ε)).comp r
    (((hasDerivAt_id r).sub_const ε).div_const ε))
  have E:HasDerivAt (fun r:ℝ=>shape ((r-ε)/ε)) (scaledJet ε r) r:=by
    apply J.congr_deriv
    unfold scaledJet
    simp;ring
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  exact profile_inside ep ⟨ht.1.le,ht.2.le⟩

def shapeMass:ℝ:=∫ t in (0:ℝ)..1,(shape t)^2
def shapeStiffness:ℝ:=∫ t in (0:ℝ)..1,(shapeJet t)^2

theorem mass_positive:0<shapeMass:=by
  unfold shapeMass
  have K:Continuous (fun t:ℝ=>shape t^2):=by unfold shape;fun_prop
  apply intervalIntegral.integral_pos zero_lt_one K.continuousOn
  · intro t _;positivity
  · exact ⟨1/2,by norm_num,by norm_num [shape]⟩

theorem stiffness_nonneg:0≤shapeStiffness:=by
  unfold shapeStiffness
  exact intervalIntegral.integral_nonneg zero_le_one (fun _ _=>sq_nonneg _)

def kineticMass(ε:ℝ):ℝ:=∫ r in ε..2*ε,scaledProfile ε r^2

theorem mass_scaling {ε:ℝ}(ep:0<ε):kineticMass ε=ε*shapeMass:=by
  unfold kineticMass shapeMass
  have E:=intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1)
    (fun r=>scaledProfile ε r^2) ε ε
  simp only [mul_zero,add_zero,mul_one,show ε+ε=2*ε by ring,smul_eq_mul] at E
  rw [←E]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have R:ε+ε*t∈Icc ε (2*ε):=⟨by nlinarith [ht.1,ep.le],by nlinarith [ht.2,ep.le]⟩
  dsimp only
  rw [profile_inside ep R,show (ε+ε*t-ε)/ε=t by field_simp;ring]

def gradientMass(ε:ℝ)(H:ℝ→ℝ):ℝ:=
  ∫ r in ε..2*ε,(H r)⁻¹*(scaledJet ε r)^2

theorem gradient_bound {ε Q:ℝ}(ep:0<ε)(Qp:0<Q)(H:ℝ→ℝ)
    (reg:ContinuousOn (fun r=>(H r)⁻¹) (Icc ε (2*ε)))
    (lo:∀r∈Icc ε (2*ε),0≤(H r)⁻¹)
    (hi:∀r∈Icc ε (2*ε),(H r)⁻¹≤16*ε^4/Q):
    gradientMass ε H≤16*ε^3/Q*shapeStiffness:=by
  unfold gradientMass
  let F:=fun r:ℝ=>(H r)⁻¹*(scaledJet ε r)^2
  have z:ε≤2*ε:=by linarith
  have B:Continuous (scaledJet ε):=by unfold scaledJet shapeJet;fun_prop
  have I:IntervalIntegrable F volume ε (2*ε):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le z]
    exact reg.mul (B.pow 2).continuousOn
  have J:IntervalIntegrable (fun r=>(16*ε^4/Q)*(scaledJet ε r)^2) volume ε (2*ε):=
    (continuous_const.mul (B.pow 2)).intervalIntegrable _ _
  have L: (∫ r in ε..2*ε,F r)≤∫ r in ε..2*ε,(16*ε^4/Q)*(scaledJet ε r)^2:=
    intervalIntegral.integral_mono_on z I J
      (fun r hr=>mul_le_mul_of_nonneg_right (hi r hr) (sq_nonneg _))
  apply L.trans_eq
  have Sub:=intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1)
    (fun r=>(16*ε^4/Q)*(scaledJet ε r)^2) ε ε
  simp only [mul_zero,add_zero,mul_one,show ε+ε=2*ε by ring,smul_eq_mul] at Sub
  rw [←Sub]
  have E:(∫ t in (0:ℝ)..1,(16*ε^4/Q)*(scaledJet ε (ε+ε*t))^2)=
      (16*ε^2/Q)*shapeStiffness:=by
    unfold shapeStiffness
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold scaledJet
    dsimp only
    rw [show (ε+ε*t-ε)/ε=t by field_simp;ring]
    field_simp <;>ring
  rw [E]
  ring

def quotient(ε:ℝ)(H:ℝ→ℝ):ℝ:=gradientMass ε H/kineticMass ε

theorem quotient_bound {ε Q:ℝ}(ep:0<ε)(Qp:0<Q)(H:ℝ→ℝ)
    (reg:ContinuousOn (fun r=>(H r)⁻¹) (Icc ε (2*ε)))
    (lo:∀r∈Icc ε (2*ε),0≤(H r)⁻¹)
    (hi:∀r∈Icc ε (2*ε),(H r)⁻¹≤16*ε^4/Q):
    0<kineticMass ε ∧ quotient ε H≤(16*shapeStiffness/(Q*shapeMass))*ε^2:=by
  rw [mass_scaling ep]
  refine ⟨mul_pos ep mass_positive,?_⟩
  unfold quotient
  rw [mass_scaling ep]
  apply (div_le_iff₀ (mul_pos ep mass_positive)).mpr
  have G:=gradient_bound ep Qp H reg lo hi
  apply G.trans_eq
  field_simp [mass_positive.ne',Qp.ne',ep.ne'] <;>ring

#print axioms actual_profile_jet
#print axioms profile_left
#print axioms profile_right
#print axioms mass_scaling
#print axioms quotient_bound
end AdS5CFT4.Moduli.MovingF1
