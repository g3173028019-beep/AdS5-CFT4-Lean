import AdS5CFT4.Moduli.CoulombThermalVirtualPhoton
import AdS5CFT4.Moduli.CoulombForwardMultipletWard
noncomputable section
namespace AdS5CFT4.Moduli.ThermalFullAbelian
open Real Finset MeasureTheory Set
open AdS5CFT4.Moduli.Black.Gas (bose fermi bose_integral fermi_integral bose_integrable fermi_integrable)
open AdS5CFT4.Moduli.ThermalVirtualPhoton (Wcoeff photonFreeCorrection actual_virtual_power_tail)
open scoped BigOperators Matrix
abbrev Species:=Finset (Fin 4)
def bosons:Finset Species:=univ.filter (fun S=>S.card%2=0)
def fermions:Finset Species:=univ.filter (fun S=>S.card%2=1)
lemma actual_bosons_card:bosons.card=8:=by decide
lemma actual_fermions_card:fermions.card=8:=by decide
-- Literal ordinary thermal trace over one-particle occupation labels.
def fullRad(β p:ℝ):ℝ:=(∑_a∈bosons,bose β p)+(∑_a∈fermions,fermi β p)
def photonRad(β p:ℝ):ℝ:=2*bose β p
lemma fullRad_point(β p:ℝ):fullRad β p=8*bose β p+8*fermi β p:=by
 simp [fullRad,Finset.sum_const,actual_bosons_card,actual_fermions_card,nsmul_eq_mul]
lemma fullRad_int {β:ℝ}(bp:0<β):IntegrableOn (fullRad β) (Ioi 0):=by
 change IntegrableOn (fun p:ℝ=>fullRad β p) (Ioi 0)
 simp_rw [fullRad_point]
 exact ((bose_integrable bp).const_mul 8).add ((fermi_integrable bp).const_mul 8)
theorem actual_full_radial {β:ℝ}(bp:0<β):(∫p in Ioi (0:ℝ),fullRad β p)=π^4/β^4:=by
 simp_rw [fullRad_point]
 rw [integral_add ((bose_integrable bp).const_mul 8) ((fermi_integrable bp).const_mul 8),integral_const_mul,integral_const_mul,bose_integral bp,fermi_integral bp]
 ring
-- The normalized s² forward angular average on the actual relative S².
def angleMean:ℝ:=(1/2)*(∫θ in (0:ℝ)..π,sin θ*(1-cos θ)^2)
lemma actual_angleJet(θ:ℝ):HasDerivAt (fun x:ℝ=>(1-cos x)^3/3) (sin θ*(1-cos θ)^2) θ:=by
 apply ((((Real.hasDerivAt_cos θ).const_sub 1).pow 3).div_const 3).congr_deriv
 ring
theorem actual_angle_mean:angleMean=4/3:=by
 unfold angleMean
 have C:Continuous (fun θ:ℝ=>sin θ*(1-cos θ)^2):=by fun_prop
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>actual_angleJet θ) (C.intervalIntegrable ..)]
 norm_num [Real.cos_pi]
-- A scalar forward kernel has pair's measured radial products. The
-- Born/Hamiltonian thermal trace input, including identical-particle
-- normalization, is calibrated against the actual photon contraction.
def pairMeasure (r:ℝ→ℝ):ℝ:=∫p in Ioi (0:ℝ),∫q in Ioi (0:ℝ),r p*r q
lemma actual_pairMeasure(r:ℝ→ℝ):pairMeasure r=(∫p in Ioi (0:ℝ),r p)^2:=by
 unfold pairMeasure
 simp_rw [integral_const_mul]
 rw [integral_mul_const,pow_two]
def forwardFree(e M:ℝ)(r:ℝ→ℝ):ℝ:= -2*Wcoeff e M*angleMean*pairMeasure r/(2*π^2)^2

theorem actual_photon_calibration {M T:ℝ}(mp:0<M)(tp:0<T)(e:ℝ):
 forwardFree e M (photonRad T⁻¹)=photonFreeCorrection e M T:=by
 rw [actual_virtual_power_tail mp tp]
 unfold forwardFree Wcoeff photonRad
 rw [actual_angle_mean,actual_pairMeasure,integral_const_mul,bose_integral (inv_pos.mpr tp)]
 field_simp [mp.ne',tp.ne',pi_ne_zero] <;>ring
-- Explicit finite-matrix readout: projected zero-temperature Ward
-- premises force equality of all forward diagonal species elements.
open AdS5CFT4.Moduli.ForwardMultiplet in
theorem actual_same_forwardDiagonal(A:Op)(lam lt:Spin)(hd:spinDet lam≠0)(ht:spinDet lt≠0)
 (hq:∀α a,comm A (mix creator lam α a)=0)(hb:∀α a,comm A (mix annihilator lt α a)=0)
 (S U:State):A S S=A U U:=by
 obtain ⟨z,h⟩:=actual_forward_species_scalar A lam lt hd ht hq hb
 rw [h]
 simp [Matrix.one_apply,Matrix.smul_apply]

def fullAbelianCorrection(e M T:ℝ):ℝ:=forwardFree e M (fullRad T⁻¹)
theorem actual_full_multiplet_coefficient {M T:ℝ}(mp:0<M)(tp:0<T)(e:ℝ):
 fullAbelianCorrection e M T= -(e^4*π^2*T^8)/(24*M^4):=by
 unfold fullAbelianCorrection forwardFree Wcoeff
 rw [actual_angle_mean,actual_pairMeasure,actual_full_radial (inv_pos.mpr tp)]
 field_simp [mp.ne',tp.ne',pi_ne_zero] <;>ring

theorem actual_full_to_photon {M T:ℝ}(mp:0<M)(tp:0<T)(e:ℝ):
 fullAbelianCorrection e M T=(225/4)*photonFreeCorrection e M T:=by
 rw [actual_full_multiplet_coefficient mp tp,actual_virtual_power_tail mp tp]
 ring
#print axioms actual_bosons_card
#print axioms actual_fermions_card
#print axioms actual_full_radial
#print axioms actual_angle_mean
#print axioms actual_same_forwardDiagonal
#print axioms actual_photon_calibration
#print axioms actual_full_multiplet_coefficient
#print axioms actual_full_to_photon
end AdS5CFT4.Moduli.ThermalFullAbelian
