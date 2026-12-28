import AdS5CFT4.Protected.IIBInternalAngularRead
/-! Both signed internal curl modes, a nonzero actual component
of the holomorphic family, and their original RR-reduced scalar
masses. Conjugation is an actual continuous real-linear map, so
the opposite branch has the opposite signed imaginary curl. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open AdS5CFT4.Moduli.IIB.RR
open ThreeForm Finset Complex
open scoped BigOperators ComplexConjugate
def conjField(W:ThreeForm.Field):ThreeForm.Field:=fun y I=>conj (W y I)
lemma d5_conj(W:ThreeForm.Field)(y:FChart)(I:Slot5)(h:smoothAt W y):
 d5 (conjField W) y I=conj (d5 W y I):=by
 unfold d5 conjField
 rw [map_sum]
 apply sum_congr rfl;intro i _
 have E:partDeriv (fun y=>conj (W y (I.erase i))) y i=conj (partDeriv (fun y=>W y (I.erase i)) y i):=by
   unfold partDeriv
   change fderiv ℝ ((Complex.conjCLE:ℂ→L[ℝ]ℂ) ∘ (fun y=>W y (I.erase i))) y (ThreeForm.basis i)=_
   rw [((Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp y (h _).hasFDerivAt).fderiv]
   rfl
 rw [E,map_mul,map_pow,map_neg,map_one]
lemma star_conj(L:ℝ)(q:ℕ)(W:ThreeForm.Field)(y:FChart)(I:Slot5):
 starFieldS L q (conjField W) y I=conj (starFieldS L q W y I):=by
 unfold starFieldS starS conjField
 simp [map_mul,Complex.conj_ofReal]
theorem opposite_curl{L:ℝ}(hL:0<L)(n:ℕ)(y:FChart)(I:Slot5)(hi:I.card=2):
 starFieldS L 3 (d5 (conjField (angularField n))) y I=
 Complex.I*(((n:ℝ)+3)/L:ℝ)*conjField (angularField n) y I:=by
 unfold starFieldS starS
 rw [d5_conj _ _ _ (angular_smooth n y)]
 change starFieldS L 3 (conjField (d5 (angularField n))) y I=_
 rw [star_conj,actual_internal_curl hL n y I hi]
 unfold conjField
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast;ring
def sampleSlot:Slot5:={1,3}
lemma sampleCard:sampleSlot.card=2:=by decide
lemma sampleFrame:normalSlot sampleSlot=({0,2,4}:Slot):=by decide
lemma sampleIndex:ix (normalSlot sampleSlot) 0=0 ∧ ix (normalSlot sampleSlot) 1=2 ∧ ix (normalSlot sampleSlot) 2=4:=by decide
lemma zeroFrame:reflectionW (0:FChart)=basis6 0:=by
 funext i;refine Fin.cases ?_ (fun j=>?_) i <;>simp [reflectionW,basis6]
lemma zeroRadius:sphereMap (0:FChart)= -basis6 0:=by
 rw [radius_reflection,zeroFrame];funext i;refine Fin.cases ?_ (fun j=>?_) i <;>simp [rCol,basis6,q6,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;>norm_num
lemma zeroTangent(i:Axis)(h:i≠0):rCol (reflectionW (0:FChart)) i=basis6 i:=by
 rw [zeroFrame]
 have E:basis6 0 i=0:=by simp [basis6,h]
 unfold rCol;rw [E];simp
theorem nonzero_internal(n:ℕ):angularField n (0:FChart) sampleSlot≠0:=by
 rw [coordinate_h n _ _ sampleCard,zeroRadius,←actual_reflection,sampleIndex.1,sampleIndex.2.1,sampleIndex.2.2,
   zeroTangent 2 (by decide),zeroTangent 4 (by decide)]
 have E:rCol (reflectionW (0:FChart)) 0= -basis6 0:=by rw [←radius_reflection,zeroRadius]
 rw [E,omegaCam_read]
 unfold Zx Ax Bx holRow
 simp [linC_basis,den,δdot] <;>norm_num
lemma nonzero_star{L:ℝ}(hL:0<L)(n:ℕ):
 starFieldS L 2 (angularField n) (0:FChart) sampleSlotᶜ≠0:=by
 unfold starFieldS starS
 rw [compl_compl]
 have H:signS sampleSlot≠0:=by decide
 exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (show hScale (sScale L (0:FChart)) 2>0 by unfold hScale;positivity [positive_s hL (0:FChart)]).ne') (by exact_mod_cast H)) (nonzero_internal n)
theorem nonzero_star_opposite{L:ℝ}(hL:0<L)(n:ℕ):
 starFieldS L 2 (conjField (angularField n)) (0:FChart) sampleSlotᶜ≠0:=by
 rw [star_conj];exact (map_ne_zero (starRingEnd ℂ)).mpr (nonzero_star hL n)
end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.opposite_curl
#print axioms AdS5CFT4.Protected.KK.InternalTwo.nonzero_internal
