import AdS5CFT4.Protected.QuarterMixedCenteredSlots
import AdS5CFT4.Protected.QuarterMixedPhysicalPolarization
/-! The literal centered double-trace light operator has the
same mixed coefficient as its raw U(N) version, since every
actual center contraction vanishes on the two heavy states.
Its independently measured norm is different. Keep the
stripped color coefficient and actual null R-polarization
coefficient distinct. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Finset Complex
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Quarter
open AdS5CFT4.Protected

def centeredDoubleSource(N:ℕ):ℂ:=
 2*(∑e:Edge N,∑g:Edge N,centeredQuartet e (swapE e) g (swapE g) (physicalP N) (Dpoly N))+
 4*(∑e:Edge N,∑f:Edge N,centeredQuartet e f e f (physicalP N) (Dpoly N))

theorem actual_centered_source(N:ℕ)(hN:0<N):
 centeredDoubleSource N=doubleSource (physicalP N):=by
 unfold centeredDoubleSource
 simp_rw [actual_centered_quartet _ _ _ _ _ _ (actual_P_center N hN.ne') (actual_D_center N)]
 rfl

def suDen(N:ℕ):ℝ:=
 (Gaussian.inner (physicalP N) (physicalP N)).re*
 (Gaussian.inner (Dpoly N) (Dpoly N)).re*
 (Gaussian.inner (OneBridge.tTrace N 2*OneBridge.tTrace N 2) (OneBridge.tTrace N 2*OneBridge.tTrace N 2)).re

theorem exact_SU_mixed_square(N:ℕ)(hN:3≤N):
 normSq (centeredDoubleSource N)/suDen N=16*((N:ℝ)^2-4)/(9*((N:ℝ)^2-1)*((N:ℝ)^2+1)):=by
 unfold suDen
 rw [actual_centered_source N (by omega),physical_mixed_PD N (by omega),actual_norm N (by omega),actual_D_norm,
   OneBridge.su_double_norm (by omega)]
 have A:(3:ℝ)≤N:=by exact_mod_cast hN
 have B:(N:ℝ)^2-1≠0:=ne_of_gt (by nlinarith [sq_nonneg ((N:ℝ)-3)])
 have C:(N:ℝ)^2-4≠0:=ne_of_gt (by nlinarith [sq_nonneg ((N:ℝ)-3)])
 have M:16*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2-4)=
   ((16*(N:ℝ)*((N:ℝ)^2-1)*((N:ℝ)^2-4):ℝ):ℂ):=by push_cast;rfl
 have P0:6*((N:ℂ)^2-1)*((N:ℂ)^2-4)=((6*((N:ℝ)^2-1)*((N:ℝ)^2-4):ℝ):ℂ):=by push_cast;rfl
 have D0:3*(N:ℂ)^2*((N:ℂ)^2-1)=((3*(N:ℝ)^2*((N:ℝ)^2-1):ℝ):ℂ):=by push_cast;rfl
 have L0:8*((N:ℂ)^2-1)*((N:ℂ)^2+1)=((8*((N:ℝ)^2-1)*((N:ℝ)^2+1):ℝ):ℂ):=by push_cast;rfl
 rw [M,P0,D0,L0,normSq_ofReal,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]
 field_simp [B,C,show (N:ℝ)≠0 by positivity,show (N:ℝ)^2+1≠0 by positivity]
 ring

theorem actual_physical_null_SU_square(N:ℕ)(hN:3≤N):
 normSq (physicalRFactor*centeredDoubleSource N)/suDen N=
 ((N:ℝ)^2-4)/(144*((N:ℝ)^2-1)*((N:ℝ)^2+1)):=by
 rw [normSq_mul,actual_R_factor,show normSq (1/16:ℂ)=1/256 by norm_num [normSq_div],
    mul_div_assoc,exact_SU_mixed_square N hN]
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring

#print axioms actual_centered_source
#print axioms exact_SU_mixed_square
#print axioms actual_physical_null_SU_square
end AdS5CFT4.Protected.QuarterMixed
