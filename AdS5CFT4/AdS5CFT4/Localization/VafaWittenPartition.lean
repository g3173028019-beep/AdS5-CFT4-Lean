import AdS5CFT4.Localization.VafaWittenFlux
import AdS5CFT4.Localization.VafaWittenEta
/-! # Exact modular S,T test for the original SU(2) / SO(3) K3 sectors
Using the physical candidate eta-sector formula (hep-th/9408074
Eqs.4.12--4.18) and the K3 mod-two lattice input, prove its literal
Fourier reweighting on every flux, not merely agreement of aggregate
weights. No intersection-cohomology comparison or full untwisted
nonperturbative SYM duality is asserted.
-/
open Finset Complex UpperHalfPlane
noncomputable section
namespace AdS5CFT4.Localization.VafaWittenPartition
open VafaWittenFlux VafaWittenEta
def Z {g:ℕ}(v:Flux g)(z:ℍ):ℂ:=(if v=zeroFlux g then A z/4 else 0)+B z/2+(q v:ℂ)*etaShift z/2
theorem scalar_zero {g:ℕ}(v:Flux g):(if v=zeroFlux g then (q v:ℂ) else 1)=1:=by
  split_ifs with E
  · subst v;simp [q_zero]
  · rfl
theorem square {g:ℕ}(v:Flux g):(q v:ℂ)*(q v:ℂ)=1:=by exact_mod_cast q_square v
theorem plain_c {g:ℕ}(v:Flux g):(∑u:Flux g,(chi v u:ℂ))=if v=zeroFlux g then 4^g else 0:=by
  by_cases E:v=zeroFlux g
  · have H:=plain v
    rw [if_pos E] at H ⊢;exact_mod_cast H
  · have H:=plain v
    rw [if_neg E] at H ⊢;exact_mod_cast H
theorem twisted_c {g:ℕ}(v:Flux g):(∑u:Flux g,(chi v u:ℂ)*(q u:ℂ))=2^g*(q v:ℂ):=by
  exact_mod_cast twisted v
theorem delta_sum {g:ℕ}(v:Flux g)(a:ℂ):
    (∑u:Flux g,(chi v u:ℂ)*(if u=zeroFlux g then a else 0))=a:=by
  have E(u:Flux g):(chi v u:ℂ)*(if u=zeroFlux g then a else 0)=(if u=zeroFlux g then a else 0):=by
    split_ifs with H
    · subst u;simp [chi_zero]
    · simp
  simp_rw [E];simp
theorem Fourier {g:ℕ}(v:Flux g)(z:ℍ):
    (∑u:Flux g,(chi v u:ℂ)*Z u z)=A z/4+(if v=zeroFlux g then 4^g else 0)*B z/2+2^g*(q v:ℂ)*etaShift z/2:=by
  unfold Z
  simp_rw [mul_add,sum_add_distrib]
  rw [delta_sum]
  have E(u:Flux g):(chi v u:ℂ)*(B z/2)=(chi v u:ℂ)*(B z/2):=rfl
  rw [←sum_mul]
  have D(u:Flux g):(chi v u:ℂ)*((q u:ℂ)*etaShift z/2)=((chi v u:ℂ)*(q u:ℂ))*(etaShift z/2):=by ring
  simp_rw [D];rw [←sum_mul,plain_c,twisted_c];ring
theorem S_flux(v:Flux 11)(z:ℍ):
    Z v (S z)=w z/(2:ℂ)^11*(∑u:Flux 11,(chi v u:ℂ)*Z u z):=by
  rw [Fourier]
  unfold Z
  rw [A_S,B_S,C_S]
  by_cases E:v=zeroFlux 11
  · simp [E];ring
  · simp [E];ring
theorem T_flux {g:ℕ}(v:Flux g)(z:ℍ):Z v (T z)=(q v:ℂ)*Z v z:=by
  unfold Z
  rw [A_T,B_T,C_T]
  by_cases E:v=zeroFlux g
  · subst v;simp [q_zero];ring
  · rw [if_neg E];have H:=square v
    linear_combination -(etaShift z/2)*H
def SU2(z:ℍ):ℂ:=Z (zeroFlux 11) z/2
def SO3(z:ℍ):ℂ:=∑v:Flux 11,Z v z
theorem Z_zero(z:ℍ):Z (zeroFlux 11) z=A z/4+(B z+etaShift z)/2:=by simp [Z,q_zero];ring
theorem even {g:ℕ}(v:Flux g)(V:v≠zeroFlux g)(Q:q v=1)(z:ℍ):Z v z=(B z+etaShift z)/2:=by simp [Z,V,Q];ring
theorem odd {g:ℕ}(v:Flux g)(Q:q v= -1)(z:ℍ):Z v z=(B z-etaShift z)/2:=by
  have V:v≠zeroFlux g:=by intro E;subst v;simp [q_zero] at Q
  simp [Z,V,Q];ring
theorem SU2_explicit(z:ℍ):SU2 z=A z/8+B z/4+etaShift z/4:=by rw [SU2,Z_zero];ring
theorem SO3_explicit(z:ℍ):SO3 z=A z/4+2^21*B z+2^10*etaShift z:=by
  have E:=Fourier (zeroFlux 11) z
  simp only [zero_left,Int.cast_one,one_mul,if_pos rfl,if_true,q_zero] at E
  unfold SO3
  rw [E]
  ring
theorem S_SU2(z:ℍ):SU2 (S z)=w z/(2:ℂ)^12*SO3 z:=by
  unfold SU2 SO3
  rw [S_flux]
  simp only [zero_left,Int.cast_one,one_mul]
  ring
theorem S_SO3(z:ℍ):SO3 (S z)=w z*(2:ℂ)^12*SU2 z:=by
  rw [SO3_explicit,A_S,B_S,C_S,SU2_explicit]
  ring
theorem T_SU2(z:ℍ):SU2 (T z)=SU2 z:=by unfold SU2;rw [T_flux];simp [q_zero]
#print axioms S_flux
#print axioms T_flux
#print axioms S_SU2
#print axioms S_SO3
end AdS5CFT4.Localization.VafaWittenPartition
