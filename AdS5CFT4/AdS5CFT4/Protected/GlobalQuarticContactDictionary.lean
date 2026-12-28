import AdS5CFT4.Protected.GlobalQuarticContactPair
import AdS5CFT4.Protected.GlobalQuarticEnergy
import AdS5CFT4.Protected.ContactMellinAmplitude
import AdS5CFT4.Protected.ScalarBoundaryFlux
/-! Independent actual scalar contact log and global two-particle
Fock first-order energy dictionary. No superconformal shift or
physical IIB quartic coupling is assumed. The selected canonical
scalar contact uses the ordinary perturbative local vertex −g,
unit-normalized boundary fields and the standard scalar primary
lowest-twist (generalized-free) coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic
open Real Filter Set
open scoped Topology
open ContactLog AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin

lemma exact_contact_coefficient {d:ℝ}(hd:2≤d):
 amplitude d*Gamma (2*d)*beta d d^2=π^2/(2*(2*d-2)*(2*d-1)):=by
 have D:0<d:=by linarith
 have G:Gamma d≠0:=(Gamma_pos_of_pos D).ne'
 have H:Gamma (2*d)≠0:=(Gamma_pos_of_pos (by positivity :0<2*d)).ne'
 have A:0<2*d-2:=by linarith
 have B:0<2*d-1:=by linarith
 have C:Gamma (2*d)=(2*d-1)*((2*d-2)*Gamma (2*d-2)):=by
   rw [show Gamma (2*d)=(2*d-1)*Gamma (2*d-1) by
     convert Gamma_add_one B.ne' using 1 <;>congr 1 <;>ring,
     show Gamma (2*d-1)=(2*d-2)*Gamma (2*d-2) by
     convert Gamma_add_one A.ne' using 1 <;>congr 1 <;>ring]
 calc _=π^2/2*Gamma (2*d-2)/Gamma (2*d):=by
       unfold amplitude beta
       rw [show d+d=2*d by ring]
       field_simp [G,H] <;>ring
     _=_:=by
       rw [C]
       apply (div_eq_div_iff (mul_ne_zero B.ne' (mul_ne_zero A.ne' (Gamma_pos_of_pos A).ne'))
         (mul_ne_zero (mul_ne_zero (by norm_num) A.ne') B.ne')).2
       ring

/-- The true contact position profile at V=1, from the original
positive parameter integral and the uniform angular endpoint estimate. -/
theorem actual_D_log(n:ℕ)(hn:1≤n):
 Tendsto (fun U=>contactProfile ((n:ℝ)+1) U 1/(-log U)) (𝓝[>] (0:ℝ))
   (𝓝 (π^2/(2*(2*((n:ℝ)+1)-2)*(2*((n:ℝ)+1)-1)))):=by
 let d:ℝ:=(n:ℝ)+1
 have hd:2≤d:=by
   have H:(1:ℝ)≤n:=by exact_mod_cast hn
   dsimp [d]
   linarith
 have H: Tendsto (fun U=> (amplitude d*Gamma (2*d)*beta d d)*(angularIntegral n U/(-log U))) (𝓝[>] 0)
     (𝓝 (amplitude d*Gamma (2*d)*beta d d*angularMass n)) :=
   (physical_angular_log_limit n).const_mul _
 rw [actual_angular_mass] at H
 change Tendsto _ _ (𝓝 (amplitude d*Gamma (2*d)*beta d d*beta d d)) at H
 rw [mul_assoc (amplitude d*Gamma (2*d)) (beta d d) (beta d d),←pow_two,exact_contact_coefficient hd] at H
 refine H.congr' ?_
 filter_upwards [self_mem_nhdsWithin, (show Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))] with U h0 h1
 unfold contactProfile
 rw [physical_angular_reduction n ⟨h0,h1⟩]
 dsimp [d]
 ring

/-- Independent unit-field consistency for standard Δ>2: the
Poincaré source normalization divided by 2Δ−4 and L³ agrees with
the actual globally measured extrapolate two-point coefficient.
The BF case is not assigned this singular source prescription. -/
theorem source_matches_global {L d:ℝ}(hL:0<L)(hd:2<d):
 normFactor L d=(AdS5CFT4.Protected.Witten.kernelMass 4 d)⁻¹/((2*d-4)*L^3):=by
 rw [actual_norm_factor hL hd.le,AdS5CFT4.Protected.Witten.source_prefactor hd]
 apply (eq_div_iff (mul_ne_zero (show 2*d-4≠0 by linarith) (pow_ne_zero _ hL.ne'))).2
 field_simp [hL.ne',Real.pi_ne_zero] <;>ring

/-- Standard perturbative real local quartic vertex contributes
−g to the contact, after the 4! Wick permutations cancel 1/4!.
Boundary unit two-point operator uses one sqrt(C_b) per external
leg in the canonical extrapolate normalization; four legs hence
C_b². U^d converts the already checked symmetric x13 x24 profile
to the conventional x12 x34 OPE prefactor. -/
def canonicalReduced(L d g U:ℝ):ℝ:=
 -g*L^5*(normFactor L d)^2*U^d*contactProfile d U 1

lemma coeff_matches_Fock {L d:ℝ}(hL:0<L)(hd:2≤d)(g:ℝ):
 (g*L^5*(normFactor L d)^2)*(π^2/(2*(2*d-2)*(2*d-1)))=energyRead L d g 2:=by
 rw [actual_norm_factor hL hd,(physical_energy_shift hL hd g).2.2]
 field_simp [hL.ne',Real.pi_ne_zero,show 2*d-2≠0 by linarith,show 2*d-1≠0 by linarith]
 <;>ring

theorem actual_contact_energy_dictionary {L:ℝ}(hL:0<L)(g:ℝ)(n:ℕ)(hn:1≤n):
 Tendsto (fun U=>canonicalReduced L ((n:ℝ)+1) g U/(U^((n:ℝ)+1)*log U)) (𝓝[>] (0:ℝ))
    (𝓝 (energyRead L ((n:ℝ)+1) g 2)):=by
 let d:ℝ:=(n:ℝ)+1
 have hd:2≤d:=by
   have H:(1:ℝ)≤n:=by exact_mod_cast hn
   dsimp [d]
   linarith
 have H: Tendsto (fun U=>g*L^5*(normFactor L d)^2*(contactProfile d U 1/(-log U)))
     (𝓝[>] 0) (𝓝 ((g*L^5*(normFactor L d)^2)*(π^2/(2*(2*d-2)*(2*d-1))))) :=
   (actual_D_log n hn).const_mul _
 rw [coeff_matches_Fock hL hd g] at H
 refine H.congr' ?_
 filter_upwards [self_mem_nhdsWithin,(show Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))] with U h0 h1
 unfold canonicalReduced
 have Q:0<U^d:=rpow_pos_of_pos h0 d
 have N:log U≠0:=(log_neg h0 h1).ne
 change g*L^5*(normFactor L d)^2*(contactProfile d U 1/(-log U))=
   (-g*L^5*(normFactor L d)^2*U^d*contactProfile d U 1)/(U^d*log U)
 field_simp [Q.ne',N] <;>ring

/-- Genuine lowest scalar two-quantum matrix element from the same
canonical oscillator, rather than a fitted MFT coefficient. -/
theorem pair_creation_read:read 2 (ad (ad (basis 0)))^2=2:=by
 rw [actual_read]
 norm_num [ad,basis,sq_sqrt (by norm_num:0≤(2:ℝ))]

/-- The genuine exponent derivative of the lowest scalar block's
leading U^(d+γ/2) coefficient 2. Identifying this with the lowest
normalized scalar conformal primary is the standard free-primary
OPE dictionary; the factor 2 itself is independently checked. -/
theorem actual_primary_log_derivative(d:ℝ){U:ℝ}(hU:0<U):
 HasDerivAt (fun γ:ℝ=>2*U^(d+γ/2)) (U^d*log U) 0:=by
 have H:=((((hasDerivAt_id (0:ℝ)).div_const 2).const_add d).const_mul (log U)).exp.const_mul 2
 convert H using 1
 · funext γ
   rw [Real.rpow_def_of_pos hU]
   simp [mul_comm]
 · rw [Real.rpow_def_of_pos hU];simp;ring

#print axioms actual_D_log
#print axioms source_matches_global
#print axioms actual_contact_energy_dictionary
#print axioms pair_creation_read
#print axioms actual_primary_log_derivative
end AdS5CFT4.Protected.GlobalQuartic
