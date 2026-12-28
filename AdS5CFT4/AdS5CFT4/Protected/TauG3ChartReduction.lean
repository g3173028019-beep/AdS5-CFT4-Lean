import AdS5CFT4.Protected.TauG3ChartGradient
/-! Coordinate scalar/tangent inverse-metric pair equals physical
round global sphere pair. Both selected same-angle and conjugate
opposite-angle profiles are covered, using the actual exterior
derivative and all five singleton slots in the stereographic chart. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex Finset
open scoped Classical ComplexConjugate
lemma singleton_filter:
 (univ.filter fun I:Slot=>I.card=1)=(univ:Finset Idx).image fun i=>({i}:Slot):=by
 ext I
 simp only [mem_filter,mem_univ,true_and,card_eq_one,mem_image]
 constructor
 · rintro ⟨a,h⟩; exact ⟨a,h.symm⟩
 · rintro ⟨a,h⟩; exact ⟨a,h.symm⟩

lemma pair_singletons(b:ℝ)(Y Z:Chart→ℂ)(y:Chart):
 spherePair b 1 (d5 (yField Y) y) (d5 (yField Z) y)=
 (∑i:Idx,partDeriv Y y i*partDeriv Z y i)/(b:ℂ)^2:=by
 unfold spherePair
 rw [←sum_filter,singleton_filter,sum_image]
 · simp_rw [singleton_grad,pow_one]
   push_cast
   rw [sum_div]
 · intro i _ j _ h
   simpa using h

lemma derivative_conj(Y:Chart→ℂ)(y:Chart)(i:Idx)(h:DifferentiableAt ℝ Y y):
 partDeriv (fun u=>conj (Y u)) y i=conj (partDeriv Y y i):=by
 unfold partDeriv
 change fderiv ℝ ((Complex.conjCLE:ℂ→L[ℝ]ℂ)∘Y) y (basis i)=_
 rw [((Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp y h.hasFDerivAt).fderiv]
 rfl

lemma scale_read(L:ℝ)(y:Chart): (sScale L y:ℂ)=2*(L:ℂ)/denominator y:=by
 rw [den_real]
 unfold sScale
 push_cast
 rfl

theorem actual_same_metric{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart):
 spherePair (sScale L y) 1 (d5 (yField (selectedY (n+1))) y)
  (d5 (yField (selectedY (n+1))) y)=
 (sameGrad (n+1) (stereoPoint y))/(L:ℂ)^2:=by
 rw [pair_singletons,scale_read]
 unfold sameGrad
 rw [←actual_chart_same]
 have E(i:Idx):partDeriv (selectedY (n+1)) y i*partDeriv (selectedY (n+1)) y i/
    (2*(L:ℂ)/denominator y)^2=
  (denominator y/2*partDeriv (selectedY (n+1)) y i)^2/(L:ℂ)^2:=by
  field_simp [den_ne y,show (L:ℂ)≠0 by exact_mod_cast hL.ne'] <;>ring
 simp_rw [sum_div,E]

theorem actual_opp_metric{L:ℝ}(hL:0<L)(n:ℕ)(y:Chart):
 spherePair (sScale L y) 1 (d5 (yField (selectedY (n+1))) y)
  (d5 (yField (fun u=>conj (selectedY (n+1) u))) y)=
 (oppGrad (n+1) (stereoPoint y))/(L:ℂ)^2:=by
 rw [pair_singletons,scale_read]
 have H:DifferentiableAt ℝ (selectedY (n+1)) y:=smooth_term _ _ _
 simp_rw [derivative_conj _ _ _ H,mul_comm _ (conj _),←normSq_eq_conj_mul_self]
 unfold oppGrad
 have K(i:InternalTwo.Axis):tangentGradient (n+1) (stereoPoint y) i*conj (tangentGradient (n+1) (stereoPoint y) i)=
  (normSq (tangentGradient (n+1) (stereoPoint y) i):ℂ):=by
  rw [mul_comm,←normSq_eq_conj_mul_self]
 simp_rw [K,←Complex.ofReal_sum,←actual_chart_opp]
 have E(i:Idx):(normSq (partDeriv (selectedY (n+1)) y i):ℂ)/(2*(L:ℂ)/denominator y)^2=
  (normSq (denominator y/2*partDeriv (selectedY (n+1)) y i):ℂ)/(L:ℂ)^2:=by
   rw [normSq_mul,den_real,normSq_div,normSq_ofReal,show normSq (2:ℂ)=4 by norm_num]
   push_cast
   field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne',show ((1+∑i:Idx,y i^2:ℝ):ℂ)≠0 by rw [←den_real];exact den_ne y] <;>ring
 simp_rw [Complex.ofReal_sum,sum_div,E]

#print axioms actual_same_metric
#print axioms actual_opp_metric
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
