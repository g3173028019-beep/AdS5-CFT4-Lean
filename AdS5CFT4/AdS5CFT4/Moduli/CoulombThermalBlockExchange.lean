import AdS5CFT4.Moduli.CoulombBifundamentalLoopColor
import AdS5CFT4.Moduli.CoulombThermalFullAbelian
/-! Mixed virtual massive W interaction between two separated thermal
blocks, selected leading local one-loop F⁴ and first-order thermal
Born trace. For fixed diagonal forward colors A in left and B in
right, only these two generators occur (they commute as true left
and right bifundamental actions). Physical commuting four-point
vertex/one-multiplet forward Ward and normal-order prescription
are those of ThermalFullAbelian, not a full non-Abelian effective
action. Trace(A²)=Trace(B²)=1/2 in canonical gYM convention. Two
ordered bath cross terms are counted; subtract self-bath terms.
The 10d comparison is only leading massless graviton exchange of
fixed-charge excess traceless thermal stress, no transverse source,
no excess RR or dilaton monopole, same Green/κ normalization as
D3VelocityExchange. No full equilibrium or equal-coupling EOS. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBlockExchange
open Matrix Finset Real
open AdS5CFT4.Moduli.CoulombBlock.LoopColor (Mat L R two_two_ordered)
open AdS5CFT4.Moduli.ThermalFullAbelian (fullAbelianCorrection actual_full_multiplet_coefficient)
open AdS5CFT4.Moduli.Black.Gas (freeEnergyDensity free_density)
open scoped Matrix BigOperators
/-- Original selected finite-color W loop: each of the two
same-label insertions is an actual left/right matrix action. -/
def colourWeight {N M:ℕ}(A:Mat N)(B:Mat M):ℝ:=((L M A*L M A*R N B*R N B).trace).re
lemma actual_colour {N M:ℕ}(A:Mat N)(B:Mat M)
 (hA:(A*A).trace=(1/2:ℂ))(hB:(B*B).trace=(1/2:ℂ)):colourWeight A B=1/4:=by
 unfold colourWeight;rw [two_two_ordered,hA,hB];norm_num
variable {ι κ:Type*}[Fintype ι][Fintype κ]
/-- Actual mixed (two distinct baths) ordered color trace of the
calibrated single-multiplet forward kernel at equal temperature. -/
def mixedFree {N M:ℕ}(A:ι→Mat N)(B:κ→Mat M)(g m T:ℝ):ℝ:=
 ∑i:ι,∑j:κ,2*colourWeight (A i) (B j)*fullAbelianCorrection g m T
theorem actual_mixedFree {N M:ℕ}(A:ι→Mat N)(B:κ→Mat M)
 (hA:∀i,(A i*A i).trace=(1/2:ℂ))(hB:∀j,(B j*B j).trace=(1/2:ℂ))
 {m T:ℝ}(mp:0<m)(tp:0<T)(g:ℝ):
 mixedFree A B g m T= -(π^2*g^4*(Fintype.card ι:ℝ)*(Fintype.card κ:ℝ)*T^8)/(48*m^4):=by
 have hcol (i:ι) (j:κ):colourWeight (A i) (B j)=1/4:=actual_colour (A i) (B j) (hA i) (hB j)
 unfold mixedFree
 simp_rw [hcol,actual_full_multiplet_coefficient mp tp]
 simp [Finset.sum_const,nsmul_eq_mul] <;>ring
/-- Actual static conformal plasma stress in the orthonormal 10d
frame: positive energy, isotropic pressure ε/3 on three spatial
worldvolume slots, zero transverse stresses. -/
def thermalStress(e:ℝ)(i:Fin 10):ℝ:=if i=0 then e else if i<4 then e/3 else 0
def sig(i:Fin 10):ℝ:=if i=0 then -1 else 1
def stressTrace(e:ℝ):ℝ:=∑i:Fin 10,sig i*thermalStress e i
def stressPair(e v:ℝ):ℝ:=∑i:Fin 10,sig i^2*thermalStress e i*thermalStress v i
lemma actual_trace(e:ℝ):stressTrace e=0:=by norm_num [stressTrace,thermalStress,sig,Fin.sum_univ_succ] <;>ring
lemma actual_pair(e v:ℝ):stressPair e v=4*e*v/3:=by norm_num [stressPair,thermalStress,sig,Fin.sum_univ_succ] <;>ring
/-- Physical static 10d exchange −κ10² G6 (T1·T2−TrT1 TrT2/8).
The Green coefficient and Einstein-frame source normalization are
standard independent physical inputs (actual D3VelocityExchange). -/
def gravity(gs α r e v:ℝ):ℝ:=
 -((2*π)^7*gs^2*α^4/2)*(1/(4*π^3*r^4))*(stressPair e v-stressTrace e*stressTrace v/8)
theorem actual_gravity_coefficient {gs α m:ℝ}(ap:0<α)(mp:0<m)(g e v:ℝ)(h:g^2=4*π*gs):
 gravity gs α (2*π*α*m) e v= -(g^4/(16*π^2*m^4))*stressPair e v:=by
 unfold gravity
 rw [actual_trace e,actual_trace v]
 have H:g^4=(4*π*gs)^2:=by rw [show g^4=(g^2)^2 by ring,h]
 rw [H]
 field_simp [ap.ne',mp.ne',pi_ne_zero] <;>ring
/-- Independent measured free stress (true Bose/Fermi integral)
inserted into the actual exchange functional. At strong coupling
the classical thermal EOS may differ, so this is a coefficient/
operator-structure match, not equality of exact thermal free energies. -/
theorem actual_thermal_stress_match {N M:ℕ}(A:ι→Mat N)(B:κ→Mat M)
 (hA:∀i,(A i*A i).trace=(1/2:ℂ))(hB:∀j,(B j*B j).trace=(1/2:ℂ))
 {gs α m T:ℝ}(ap:0<α)(mp:0<m)(tp:0<T)(g:ℝ)(h:g^2=4*π*gs):
 mixedFree A B g m T=gravity gs α (2*π*α*m) (freeEnergyDensity (Fintype.card ι:ℝ) T) (freeEnergyDensity (Fintype.card κ:ℝ) T):=by
 rw [actual_mixedFree A B hA hB mp tp,actual_gravity_coefficient ap mp g _ _ h,actual_pair]
 simp_rw [free_density tp]
 field_simp [mp.ne',pi_ne_zero] <;>ring
#print axioms actual_colour
#print axioms actual_mixedFree
#print axioms actual_trace
#print axioms actual_pair
#print axioms actual_gravity_coefficient
#print axioms actual_thermal_stress_match
end AdS5CFT4.Moduli.ThermalBlockExchange
