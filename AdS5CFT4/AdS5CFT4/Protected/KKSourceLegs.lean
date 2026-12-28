import AdS5CFT4.Protected.NormalizedWittenThree
import AdS5CFT4.Protected.BFCriticalDictionary
/-! # One source dictionary for all spherical chiral-primary dimensions k≥2
There is no division by k−2 at k=2. That leg uses the proved logarithmic
source and its measured symplectic flux, not the vanishing continuation of
the ordinary source. With either convention the physical response coefficient
satisfies R = 2π² C²/(k−1), which is what makes a BF external leg possible.
-/
noncomputable section
namespace AdS5CFT4.Protected.ChiralKK
open Real MeasureTheory Set Filter Witten Witten.Contact
open scoped Topology
def source (k:ℕ):ℝ:=if k=2 then BF.normC else boundaryC (k:ℝ)
def response (k:ℕ):ℝ:=if k=2 then BF.normC else (2*(k:ℝ)-4)*boundaryC k
def leg (k:ℕ) (z q:ℝ):ℝ:=if k=2 then BF.propagator z q else K k z q
def measuredFlux (k:ℕ) (z q:ℝ):ℝ:=if k=2 then BF.flux z q else Witten.flux k z q
theorem positive_source {k:ℕ} (h:2≤k):0<source k:=by
 unfold source
 split
 · unfold BF.normC;positivity
 · have e:2<(k:ℝ):=by exact_mod_cast (show 2<k by omega)
   unfold boundaryC;exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos pi_pos)
theorem leg_response {k:ℕ} (h:2≤k):response k=2*π^2*(source k)^2/((k:ℝ)-1):=by
 by_cases e:k=2
 · subst k;norm_num [response,source,BF.normC];field_simp [pi_ne_zero]
 · have hk:0<(k:ℝ)-1:=by
     have ey:(2:ℝ)≤k:=by exact_mod_cast h
     linarith
   rw [response,source,if_neg e,if_neg e];unfold boundaryC;field_simp [pi_ne_zero,hk.ne'];ring
theorem leg_kernel {k:ℕ} (h:2≤k) {z:ℝ} (hz:0<z) (x y:E4):
 leg k z (dist x y^2)=source k*Kraw (k:ℝ) z x y:=by
 by_cases e:k=2
 · subst k;simp only [leg,source,ite_true,Nat.cast_ofNat]
   rw [BF.actual_BF _ (sq_nonneg _)]
   unfold genK Kraw
   rw [Real.div_rpow hz.le (by positivity),Real.rpow_neg (by positivity)]
   ring
 · have hk:2<(k:ℝ):=by exact_mod_cast (show 2<k by omega)
   rw [leg,source,if_neg e,if_neg e,actual_kernel hz,div_eq_mul_inv,source_prefactor hk]
   unfold boundaryC Kraw scalarBulkKernel;ring
theorem actual_response {k:ℕ} (h:2≤k) {x y:E4} (hxy:x≠y):
 Tendsto (fun z=>measuredFlux k z (dist x y^2)) (𝓝[>] 0)
   (𝓝 (response k/(dist x y)^(2*k))) :=by
 by_cases e:k=2
 · subst k
   simpa [measuredFlux,response,BF.normC,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using BF.separated_response hxy
 · have hk:2<(k:ℝ):=by exact_mod_cast (show 2<k by omega)
   have H:=separated_two_point hk hxy
   simp only [measuredFlux,response,if_neg e,boundaryC]
   convert H using 2 <;> first | rfl | skip
   rw [show 2*(k:ℝ)=((2*k:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]
structure Charges where
 p:ℕ
 q:ℕ
 r:ℕ
 hp:0<p
 hq:0<q
 hr:0<r
namespace Charges
def k₁ (d:Charges):ℕ:=d.p+d.r
def k₂ (d:Charges):ℕ:=d.p+d.q
def k₃ (d:Charges):ℕ:=d.q+d.r
def m (d:Charges):ℕ:=d.p+d.q+d.r
lemma degrees (d:Charges):2≤d.k₁ ∧ 2≤d.k₂ ∧ 2≤d.k₃ ∧ 3≤d.m:=by
 have:=d.hp;have:=d.hq;have:=d.hr;unfold k₁ k₂ k₃ m;omega
def data (d:Charges):Data 4:=⟨d.p,d.q,d.r,by exact_mod_cast d.hp,by exact_mod_cast d.hq,
 by exact_mod_cast d.hr,by have h:(3:ℝ)≤(d.m:ℝ):=by exact_mod_cast d.degrees.2.2.2
                           unfold m at h;push_cast at h;norm_num;linarith⟩
lemma data_charge (d:Charges):
 d.data.a=(d.k₁:ℝ) ∧ d.data.b=(d.k₂:ℝ) ∧ d.data.c=(d.k₃:ℝ) ∧ d.data.u=(d.m:ℝ)-2:=by
 norm_num [Data.a,Data.b,Data.c,Data.u,data,k₁,k₂,k₃,m]
lemma double_m (d:Charges):d.k₁+d.k₂+d.k₃=2*d.m:=by unfold k₁ k₂ k₃ m;omega
end Charges
def threeDensity (d:Charges) (x y w:E4) (Z:Point 4):ℝ:=
 Z.1^(-(5:ℝ))*leg d.k₁ Z.1 (dist Z.2 x^2)*leg d.k₂ Z.1 (dist Z.2 y^2)*leg d.k₃ Z.1 (dist Z.2 w^2)
def sourceProduct (d:Charges):ℝ:=source d.k₁*source d.k₂*source d.k₃
theorem actual_contact (d:Charges) {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w):
 Integrable (threeDensity d x y w) (halfSpace 4) ∧
 (∫Z,threeDensity d x y w Z ∂halfSpace 4)=
 sourceProduct d*contactCoefficient d.data*angularShape d.data x y w:=by
 have H:threeDensity d x y w=ᵐ[halfSpace 4] fun Z=>sourceProduct d*fullDensity d.data x y w Z:=by
   have hZ:∀ᵐ Z : Point 4 ∂(halfSpace 4),0<Z.1 :=
     Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
   filter_upwards [hZ] with Z hz
   rw [threeDensity,leg_kernel d.degrees.1 hz,leg_kernel d.degrees.2.1 hz,leg_kernel d.degrees.2.2.1 hz,
     fullDensity,d.data_charge.1,d.data_charge.2.1,d.data_charge.2.2.1]
   norm_num [sourceProduct];ring
 constructor
 · exact ((full_integrable d.data hxy hyw hxw).const_mul _).congr H.symm
 · rw [integral_congr_ae H,integral_const_mul]
   change sourceProduct d*fullIntegral d.data x y w=_
   rw [contact_three d.data hxy hyw hxw];unfold angularShape;ring
end AdS5CFT4.Protected.ChiralKK
#print axioms AdS5CFT4.Protected.ChiralKK.actual_response
#print axioms AdS5CFT4.Protected.ChiralKK.actual_contact
