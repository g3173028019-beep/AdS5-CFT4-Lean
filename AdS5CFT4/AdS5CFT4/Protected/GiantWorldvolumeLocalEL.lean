import AdS5CFT4.Protected.GiantWorldvolumeCanonical
import AdS5CFT4.Protected.D3Induced

/-! Local Euler momenta and positive quadratic energy of the
canonically normalized *actual* D3 scalar action. The WZ gyroscopic
term changes the ψ momentum but cancels in the Legendre energy.
The local spatial divergence is evaluated in the unit S³ frame
by the genuine geodesic Laplacian in the normal-mode module. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Finset
open scoped Classical

def uCurrent(k:LocalMode)(i:Fin 4):ℝ:=if i=0 then k.dchi i else -k.dchi i
def vCurrent(k:LocalMode)(i:Fin 4):ℝ:=if i=0 then k.dpsi i+2*k.chi else -k.dpsi i
def yCurrent(k:LocalMode)(i:Fin 4):Four:=fun a=>if i=0 then k.dY i a else -k.dY i a

def velocityVariation(k:LocalMode):LocalMode:=⟨0,fun i=>ti i*k.dchi 0,fun i=>ti i*k.dpsi 0,fun _=>0,fun i a=>ti i*k.dY 0 a⟩
def canonicalMomentumWork(k:LocalMode):ℝ:=deriv (fun t=>canonicalDensity (perturb k (velocityVariation k) t)) 0

def energy(k:LocalMode):ℝ:=canonicalMomentumWork k-canonicalDensity k

theorem actual_velocity_work(k:LocalMode):
 canonicalMomentumWork k=spatialTimeKin k+(k.dpsi 0)^2+2*k.chi*k.dpsi 0:=by
 rw [canonicalMomentumWork,(actual_canonical_variation k (velocityVariation k)).deriv]
 simp [velocityVariation,ti,spatialTimeKin,Fin.sum_univ_succ,dot] <;>ring

theorem positive_canonical_energy(k:LocalMode):energy k=
 (spatialTimeKin k+spatialGradientKin k+dot k.Y k.Y+k.dpsi 0^2+azimuthGradient k)/2:=by
 rw [energy,actual_velocity_work,canonicalDensity]
 ring

lemma dot_pos(u:Four):0≤dot u u:=by
 unfold dot
 exact sum_nonneg fun i hi=>mul_self_nonneg _

theorem energy_nonnegative(k:LocalMode):0≤energy k:=by
 rw [positive_canonical_energy]
 have A:0 ≤ spatialTimeKin k:=add_nonneg (dot_pos _) (sq_nonneg _)
 have B:0 ≤ spatialGradientKin k:=sum_nonneg (fun i hi=>add_nonneg (dot_pos _) (sq_nonneg _))
 have C:0 ≤ azimuthGradient k:=sum_nonneg (fun i hi=>sq_nonneg _)
 have D:=dot_pos k.Y
 nlinarith [sq_nonneg (k.dpsi 0)]

theorem true_flux_prefactor(T L:ℝ)(N:ℕ)(hN:0<N)
 (h: T*(4*π^3*L^4)/(2*π)=(N:ℝ)):T*L^4=(N:ℝ)/(2*π^2)∧0<T*L^4:=by
 have H:=AdS5CFT4.Protected.D3.flux_normalization T L N h
 have E:T*L^4=(N:ℝ)/(2*π^2):=by
  apply (eq_div_iff (show (2:ℝ)*π^2≠0 by positivity)).mpr
  linear_combination H
 rw [E]
 exact ⟨rfl,div_pos (by exact_mod_cast hN) (by positivity)⟩

/-- Physical first variation decomposed into all local currents and
sources, in a genuine normal tangent frame. -/
theorem actual_local_currents(k v:LocalMode):
 deriv (fun t=>canonicalDensity (perturb k v t)) 0=
 (∑i:Fin 4,(uCurrent k i*v.dchi i+vCurrent k i*v.dpsi i+dot (yCurrent k i) (v.dY i)))-
 dot k.Y v.Y+2*k.dpsi 0*v.chi:=by
 rw [(actual_canonical_variation k v).deriv]
 rw [Fin.sum_univ_succ]
 simp [uCurrent,vCurrent,yCurrent,Fin.sum_univ_succ,dot,Fin.succ_ne_zero] <;>ring

#print axioms actual_velocity_work
#print axioms positive_canonical_energy
#print axioms energy_nonnegative
#print axioms true_flux_prefactor
#print axioms actual_local_currents
end AdS5CFT4.Protected.GiantFluct
