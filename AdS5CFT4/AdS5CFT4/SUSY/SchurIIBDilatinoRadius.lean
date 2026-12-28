import AdS5CFT4.SUSY.SchurIIBDilatinoMass
import AdS5CFT4.Moduli.D3IIBProduct
/-! Reuse independently computed genuine 10d Einstein/RR source
in the round D3 product. This fixes the positive magnitude of the
physical five-form as 4/L; different oriented Clifford conventions
are accounted for by the paper's orientation in TenGamma. Thus
F'_paper=F_phys/4 has magnitude exactly 1/L, with no fitted mass.
The internal spherical coframe scales by 1/L while the AdS jets in
this file are physical covariant jets, already in the physical frame. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
open AdS5CFT4.Moduli.IIB
theorem flux_unique {L z f:ℝ}(hL:0<L)(hz:0<z)(hf:0≤f)(x:AdS5CFT4.Perturbative.Penrose.Four)(s:AdS5CFT4.Moduli.FiveSphere):
 (∀i j:FI,tenRicci L z x s i j=RR.RRstress f (join i) (join j)) ↔ f=4/L:=by
 constructor
 · intro H
   have E:=H (.inr 0) (.inr 0)
   rw [tensor_Einstein hL hz x s,right_src f 0 0,right_src (4/L) 0 0] at E
   simp at E
   have Q:f*f=(4/L)*(4/L):=by nlinarith only [E]
   exact (mul_self_inj_of_nonneg hf (by positivity)).mp Q
 · rintro rfl i j;exact tensor_Einstein hL hz x s i j
def rrPhysical(f:ℝ):M32:=((f:ℂ)/4) • rrUnit
theorem rr_physical_normalized{L:ℝ}(hL:0<L):
 rrPhysical (4/L)=((1/(L:ℂ))) • rrUnit:=by
 unfold rrPhysical
 congr 1
 push_cast
 field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
def dilatinoPhysical(L f:ℝ)(u v:V4)(A S:Fin 5→V4):V32:=
  (∑i,GA i *ᵥ right (tens u (A i)))+
  (1/(L:ℂ)) • (∑j,GS j *ᵥ right (tens (S j) v))-
  rrPhysical f *ᵥ right (tens u v)
lemma physical_same(u v:V4)(A S:Fin 5→V4)(L:ℝ)(hL:0<L):
 dilatinoPhysical L (4/L) u v A S=
 left (tens u (dA A))+
 (1/(L:ℂ)) • (Complex.I • left (tens (dS S) v)+left (tens u v)):=by
 unfold dilatinoPhysical
 rw [rr_physical_normalized hL,Matrix.smul_mulVec,rr_right]
 simp_rw [GA,GS,oddA_right,oddS_right]
 rw [←Finset.smul_sum,left_tens_sum_a,left_tens_sum_s]
 simp [smul_add,dA,dS]
 abel
theorem physical_reduced(u v:V4)(A S:Fin 5→V4)(L:ℝ)(hL:0<L)
 (e:ℂ)(h:dS S=e • u)(hu:u≠0):
 dilatinoPhysical L (4/L) u v A S=0 ↔ dA A+((Complex.I*e+1)/(L:ℂ)) • v=0:=by
 rw [physical_same u v A S L hL,h]
 have E:left (tens u (dA A))+(1/(L:ℂ)) • (Complex.I • left (tens (e • u) v)+left (tens u v))=
    left (tens u (dA A+((Complex.I*e+1)/(L:ℂ)) • v)):=by
  ext p;rcases p with i|i
  · simp [left,tens,div_eq_mul_inv];ring
  · simp [left]
 rw [E,left_tens_injective _ _ hu]
theorem physical_light(k:ℕ)(v:V4)(A:Fin 5→V4){L:ℝ}(hL:0<L):
 dilatinoPhysical L (4/L) (lightU k) v A (lightS k)=0 ↔
 dA A-(lightMass k L:ℂ) • v=0:=by
 rw [physical_reduced _ _ _ _ L hL _ (light_eigen k) (light_nonzero k)]
 have E:(Complex.I*(Complex.I*((k:ℂ)+5/2))+1)/(L:ℂ)= -(lightMass k L:ℂ):=by
  rw [←mul_assoc,Complex.I_mul_I,neg_one_mul]
  simp [lightMass];ring
 rw [E,neg_smul,←sub_eq_add_neg]
theorem physical_heavy(k:ℕ)(v:V4)(A:Fin 5→V4){L:ℝ}(hL:0<L):
 dilatinoPhysical L (4/L) (heavyU k) v A (heavyS k)=0 ↔
 dA A-(heavyMass k L:ℂ) • v=0:=by
 rw [physical_reduced _ _ _ _ L hL _ (heavy_eigen k) (heavy_nonzero k)]
 have E:(Complex.I*(-Complex.I*((k:ℂ)+5/2))+1)/(L:ℂ)= -(heavyMass k L:ℂ):=by
  rw [←mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  simp [heavyMass];ring
 rw [E,neg_smul,←sub_eq_add_neg]
#print axioms flux_unique
#print axioms rr_physical_normalized
#print axioms physical_light
#print axioms physical_heavy
end AdS5CFT4.SUSY.IIBSpin
