import AdS5CFT4.Moduli.D3VolumeWarpReduction
/-! Nonlinear fixed-flux stability of the singlet S⁵ breathing potential.
It has a unique global minimum at the round radius, not a flat radion
modulus. The true canonical Hessian m²L²=32 is a separate check of the
heavy k=0 KK scalar. Neither quantum potential corrections nor existence
of a full finite-N dual are inferred. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real

def radiusPower(U:ℝ):ℝ:=exp (-8*U/3)
theorem radiusPower_fifth(U:ℝ):radiusPower U^5=exp (-40*U/3):=by
  unfold radiusPower
  rw [←exp_natCast_mul];push_cast;ring_nf
theorem radiusPower_square(U:ℝ):radiusPower U^2=exp (-16*U/3):=by
  unfold radiusPower
  rw [←exp_natCast_mul];push_cast;ring_nf
theorem potential_zero(L:ℝ):volumePotential L 0= -12/L^2:=by
  rw [potential_formula];simp;ring
theorem exact_potential_gap(L U:ℝ):
    volumePotential L U-volumePotential L 0=
      4/L^2*(radiusPower U-1)^2*
        (2*radiusPower U^3+4*radiusPower U^2+6*radiusPower U+3):=by
  rw [potential_formula,potential_zero,←radiusPower_fifth,←radiusPower_square]
  ring
theorem unique_global_minimum {L:ℝ}(lp:0<L)(U:ℝ):
    volumePotential L 0≤volumePotential L U∧
      (volumePotential L U=volumePotential L 0↔U=0):=by
  have p:0<radiusPower U:=exp_pos _
  have pos:0<2*radiusPower U^3+4*radiusPower U^2+6*radiusPower U+3:=by positivity
  have q:=exact_potential_gap L U
  have c:0<4/L^2:=by positivity
  constructor
  · have d:0≤4/L^2*(radiusPower U-1)^2*(2*radiusPower U^3+4*radiusPower U^2+6*radiusPower U+3):=by positivity
    linarith
  · constructor
    · intro h
      rw [h,sub_self] at q
      have z:radiusPower U-1=0:=by
        have t:4/L^2*(radiusPower U-1)^2=0:=(mul_eq_zero.mp q.symm).resolve_right pos.ne'
        have u: (radiusPower U-1)^2=0:=(mul_eq_zero.mp t).resolve_left c.ne'
        exact sq_eq_zero_iff.mp u
      have e:exp (-8*U/3)=exp 0:=by unfold radiusPower at z;rw [exp_zero];linarith
      have zz:=exp_injective e
      linarith
    · rintro rfl;rfl

theorem force_jet(L U:ℝ):
    HasDerivAt (scalarForce L)
      ((-16/3)*curvedS L U+(40/3)*fluxScaled L U) U:=by
  unfold scalarForce curvedS fluxScaled
  have d1:=(((hasDerivAt_id U).const_mul (-16)).div_const 3).exp.const_mul (4/L^2)
  have d2:=(((hasDerivAt_id U).const_mul (-40)).div_const 3).exp.const_mul (4/L^2)
  apply (d1.sub d2).congr_deriv
  simp only [id_eq];ring
theorem force_zero(L:ℝ):scalarForce L 0=0:=by simp [scalarForce,curvedS,fluxScaled]
theorem critical_iff {L:ℝ}(lp:0<L)(U:ℝ):
    deriv (volumePotential L) U=0↔U=0:=by
  rw [(potential_jet L U).deriv]
  constructor
  · intro h
    have h':scalarForce L U=0:=(mul_eq_zero.mp h).resolve_left (by norm_num)
    unfold scalarForce curvedS fluxScaled at h'
    have e:exp (-16*U/3)=exp (-40*U/3):=by
      have q:4/L^2≠0:=by positivity
      apply (mul_left_cancel₀ q)
      linarith only [h']
    have a:=exp_injective e
    linarith
  · rintro rfl;rw [force_zero,mul_zero]

theorem potential_second(L U:ℝ):
    HasDerivAt (deriv (volumePotential L))
      ((80/3)*((-16/3)*curvedS L U+(40/3)*fluxScaled L U)) U:=by
  have h:(deriv (volumePotential L))=(fun t=>(80/3)*scalarForce L t):=
    funext (fun t=>(potential_jet L t).deriv)
  rw [h];exact (force_jet L U).const_mul _
theorem force_linear(L:ℝ):
    HasDerivAt (scalarForce L) (32/L^2) 0:=by
  apply (force_jet L 0).congr_deriv
  simp [curvedS,fluxScaled];ring

theorem canonicalPotential_jet(L phi:ℝ):
    HasDerivAt (phiPotential L)
      ((80/3)*scalarForce L (phi/canonicalScale)/canonicalScale) phi:=by
  unfold phiPotential
  apply ((potential_jet L (phi/canonicalScale)).comp phi
    ((hasDerivAt_id phi).div_const canonicalScale)).congr_deriv
  simp;ring
theorem canonical_mass(L:ℝ):
    HasDerivAt (deriv (phiPotential L)) (32/L^2) 0:=by
  have eq:(deriv (phiPotential L))=(fun t=>(80/3)*scalarForce L (t/canonicalScale)/canonicalScale):=
    funext (fun t=>(canonicalPotential_jet L t).deriv)
  rw [eq]
  have h:HasDerivAt (fun t=>scalarForce L (t/canonicalScale))
      (32/L^2*(1/canonicalScale)) 0:=by
    have j:HasDerivAt (scalarForce L) (32/L^2) ((0:ℝ)/canonicalScale):=by simpa using force_linear L
    exact j.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).div_const canonicalScale)
  apply ((h.const_mul (80/3)).div_const canonicalScale).congr_deriv
  field_simp [canonicalScale_pos.ne']
  rw [canonicalScale_sq]
  ring

theorem heavy_Delta {a:ℝ}(positive:0<a):a*(a-4)=32↔a=8:=by
  constructor
  · intro h
    have z:(a-8)*(a+4)=0:=by nlinarith
    have e:=(mul_eq_zero.mp z).resolve_right (by positivity)
    linarith
  · rintro rfl;norm_num

#print axioms unique_global_minimum
#print axioms critical_iff
#print axioms canonical_mass
#print axioms heavy_Delta
end AdS5CFT4.Moduli.VolumeWarp
