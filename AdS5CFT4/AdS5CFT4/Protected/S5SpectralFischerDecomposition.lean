import AdS5CFT4.Protected.S5SpectralHarmonicRank
/-! Actual homogeneous Fischer decomposition and restriction to
the real round sphere. The measured-positive radial Laplacian
endomorphism supplies the unique trace term, not a guessed
harmonic splitting formula. Iterating this in descending degree
and r²=1 makes every literal polynomial restriction a finite
sum of true harmonic restrictions. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Spectral
open KK.Polarization MixedExchange RoundFive RoundFive.GeneralMoment MvPolynomial Finset
open scoped BigOperators
def radialEquiv(k:ℕ):Shell k≃ₗ[ℂ]Shell k:=by
 letI:=shell_finite k
 exact LinearEquiv.ofBijective (radialLap k)
   ⟨radialLap_injective k,LinearMap.injective_iff_surjective.mp (radialLap_injective k)⟩
def tracePart(k:ℕ)(p:Shell (k+2)):Shell k:=(radialEquiv k).symm (homogeneousLap k p)
def harmonicPart(k:ℕ)(p:Shell (k+2)):Shell (k+2):=p-metricInsert k (tracePart k p)
lemma tracePart_correct(k:ℕ)(p:Shell (k+2)):radialLap k (tracePart k p)=homogeneousLap k p:=
 (radialEquiv k).apply_symm_apply _
theorem genuine_fischer(k:ℕ)(p:Shell (k+2)):
 p=harmonicPart k p+metricInsert k (tracePart k p)∧lap (harmonicPart k p).val=0:=by
 constructor
 · unfold harmonicPart;abel
 · have H:homogeneousLap k (harmonicPart k p)=0:=by
     unfold harmonicPart
     rw [map_sub]
     change homogeneousLap k p-radialLap k (tracePart k p)=0
     rw [tracePart_correct,sub_self]
   exact congrArg Subtype.val H
theorem genuine_fischer_unique(k:ℕ)(p:Shell (k+2))(a:Shell (k+2))(b:Shell k)
 (h:p=a+metricInsert k b)(L:lap a.val=0):
 b=tracePart k p∧a=harmonicPart k p:=by
 have A:homogeneousLap k a=0:=Subtype.ext L
 have E:radialLap k b=radialLap k (tracePart k p):=by
   rw [tracePart_correct,h,map_add,A,zero_add]
   rfl
 have F:=radialLap_injective k E
 refine ⟨F,?_⟩
 unfold harmonicPart
 rw [←F,h];abel
lemma true_radius_eval(s:RoundFive.S):eval (real6 s) radiusSq=1:=by
 have E:=PiLp.norm_sq_eq_of_L2 (fun _:Fin 3=>ℂ) s.val
 rw [mem_sphere_zero_iff_norm.mp s.property,one_pow] at E
 simp [Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_three] at E
 unfold radiusSq real6
 simp only [map_sum,map_pow,eval_X]
 norm_num [Fin.sum_univ_six]
 have G:((s.val 0).re)^2+((s.val 0).im)^2+((s.val 1).re)^2+((s.val 1).im)^2+((s.val 2).re)^2+((s.val 2).im)^2=1:=by nlinarith [E]
 exact_mod_cast G
lemma actual_radius_CF:evalCF radiusSq=(1:CF):=by
 ext s;rw [evalCF_at,true_radius_eval];rfl
def harmonicFunctions:Set CF:={f|∃k:ℕ,∃p:P,p.IsHomogeneous k∧lap p=0∧f=evalCF p}
def harmonicFunctionsSpan:Submodule ℂ CF:=Submodule.span ℂ harmonicFunctions
lemma known_harmonic_in_span(k:ℕ)(p:P)(H:p.IsHomogeneous k)(L:lap p=0):
 evalCF p∈harmonicFunctionsSpan:=Submodule.subset_span ⟨k,p,H,L,rfl⟩
lemma harmonic_low(k:ℕ)(p:P)(H:p.IsHomogeneous k)(hk:k≤1):lap p=0:=by
 rcases k with _|k
 · rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at H
   rw [H,dlap];simp
 · have A:k=0:=by omega
   subst k
   rw [dlap];apply sum_eq_zero;intro i _
   have B:(pderiv i p).IsHomogeneous 0:=by simpa using H.pderiv (i:=i)
   rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at B
   rw [B,pderiv_C]
theorem every_homogeneous_in_span(k:ℕ)(p:P)(H:p.IsHomogeneous k):evalCF p∈harmonicFunctionsSpan:=by
 induction k using Nat.strong_induction_on generalizing p with
 | _ k ih=>
   rcases k with _|_|k
   · exact known_harmonic_in_span _ _ H (harmonic_low _ _ H (by omega))
   · exact known_harmonic_in_span _ _ H (harmonic_low _ _ H (by omega))
   · let q:Shell (k+2):=⟨p,H⟩
     have A:=genuine_fischer k q
     have E:p=(harmonicPart k q).val+(tracePart k q).val*radiusSq:=congrArg Subtype.val A.1
     rw [E,map_add,map_mul,actual_radius_CF,mul_one]
     have B:evalCF (harmonicPart k q).val∈harmonicFunctionsSpan:=
       known_harmonic_in_span _ _ (harmonicPart k q).property A.2
     have C:evalCF (tracePart k q).val∈harmonicFunctionsSpan:=
       ih k (by omega) _ (tracePart k q).property
     exact harmonicFunctionsSpan.add_mem B C
theorem every_polynomial_in_span(p:P):evalCF p∈harmonicFunctionsSpan:=by
 have E:evalCF p=∑i∈range (p.totalDegree+1),evalCF (homogeneousComponent i p):=by rw [←map_sum,sum_homogeneousComponent]
 rw [E]
 apply harmonicFunctionsSpan.sum_mem
 intro n _
 exact every_homogeneous_in_span n _ (homogeneousComponent_isHomogeneous n p)
end AdS5CFT4.Protected.S5Spectral
#print axioms AdS5CFT4.Protected.S5Spectral.genuine_fischer
#print axioms AdS5CFT4.Protected.S5Spectral.genuine_fischer_unique
#print axioms AdS5CFT4.Protected.S5Spectral.every_polynomial_in_span
