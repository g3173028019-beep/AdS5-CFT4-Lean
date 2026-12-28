import AdS5CFT4.SUSY.AbelianDualityMoebius
/-! Actual chiral field-strength transformation, canonically
normalized by √Imτ. This is the four-dimensional physical
photon phase, independently of the prior IIB spinor lift. -/
noncomputable section
open BigOperators Real
namespace AdS5CFT4.SUSY.AbelianDual
open BoundaryFree (eps)
def phaseDen(M:SL)(x y:ℝ):ℂ:=(reDen M x:ℂ)+Complex.I*(imDen M y:ℂ)
lemma phaseDen_normSq(M:SL)(x y:ℝ):Complex.normSq (phaseDen M x y)=denSq M x y:=by
 simp [phaseDen,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,denSq,pow_two]
def emPhase(M:SL)(x y:ℝ):ℂ:=phaseDen M x y/(sqrt (denSq M x y):ℂ)
theorem actual_phase_unit(M:SL)(x:ℝ){y:ℝ}(h:0<y):‖emPhase M x y‖=1:=by
 rw [emPhase,norm_div,Complex.norm_def,phaseDen_normSq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
 exact div_self (sqrt_pos.2 (den_pos M x h)).ne'
def chiPlus(E B:V)(i:Fin 3):ℂ:=(E i:ℂ)-Complex.I*(B i:ℂ)
def chiMinus(E B:V)(i:Fin 3):ℂ:=(E i:ℂ)+Complex.I*(B i:ℂ)
theorem actual_chi_plus(M:SL)(x y:ℝ)(E B:V)(i:Fin 3):
 chiPlus (newE M x y E B) (newB M x y E B) i=phaseDen M x y*chiPlus E B i:=by
 unfold chiPlus newE newB phaseDen
 push_cast;ring_nf;rw [Complex.I_sq];ring
theorem actual_chi_minus(M:SL)(x y:ℝ)(E B:V)(i:Fin 3):
 chiMinus (newE M x y E B) (newB M x y E B) i=
 ((reDen M x:ℂ)-Complex.I*(imDen M y:ℂ))*chiMinus E B i:=by
 unfold chiMinus newE newB
 push_cast;ring_nf;rw [Complex.I_sq];ring
def chiralFormPlus(E B:V)(i j:Ix):ℂ:=
 ((form E B i j:ℂ)-Complex.I*(starF (form E B) i j:ℂ))/2
def chiralFormMinus(E B:V)(i j:Ix):ℂ:=
 ((form E B i j:ℂ)+Complex.I*(starF (form E B) i j:ℂ))/2
def cForm(Z:Fin 3→ℂ)(s:ℂ):Ix→Ix→ℂ
 | .inl _,.inl _=>0
 | .inl _,.inr i=>Z i/2
 | .inr i,.inl _=> -Z i/2
 | .inr i,.inr j=>s*Complex.I/2*∑k:Fin 3,(eps i j k:ℂ)*Z k
theorem actual_plus_form(E B:V):chiralFormPlus E B=cForm (chiPlus E B) 1:=by
 funext i j
 rw [chiralFormPlus,actual_star]
 cases i <;>cases j <;>simp [form,cForm,chiPlus,Fin.sum_univ_three]
 all_goals push_cast
 all_goals ring_nf
 all_goals try rw [Complex.I_sq]
 all_goals ring
theorem actual_minus_form(E B:V):chiralFormMinus E B=cForm (chiMinus E B) (-1):=by
 funext i j
 rw [chiralFormMinus,actual_star]
 cases i <;>cases j <;>simp [form,cForm,chiMinus,Fin.sum_univ_three]
 all_goals push_cast
 all_goals ring_nf
 all_goals try rw [Complex.I_sq]
 all_goals ring
def normalizedPlus(y:ℝ)(E B:V)(i j:Ix):ℂ:=(sqrt y:ℂ)*chiralFormPlus E B i j
theorem actual_normalized_plus(M:SL)(x:ℝ){y:ℝ}(h:0<y)(E B:V)(i j:Ix):
 normalizedPlus (newY M x y) (newE M x y E B) (newB M x y E B) i j=
 emPhase M x y*normalizedPlus y E B i j:=by
 unfold normalizedPlus
 rw [actual_plus_form,actual_plus_form,newY,Real.sqrt_div h.le]
 push_cast
 simp_rw [show chiPlus (newE M x y E B) (newB M x y E B)=fun k=>phaseDen M x y*chiPlus E B k by funext k;exact actual_chi_plus M x y E B k]
 unfold emPhase
 cases i <;>cases j <;>simp [cForm,Fin.sum_univ_three] <;>ring
#print axioms actual_phase_unit
#print axioms actual_chi_plus
#print axioms actual_plus_form
#print axioms actual_minus_form
#print axioms actual_normalized_plus
end AdS5CFT4.SUSY.AbelianDual
