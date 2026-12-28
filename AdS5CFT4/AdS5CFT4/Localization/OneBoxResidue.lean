import AdS5CFT4.Localization.OneBoxPartial
import Mathlib.Algebra.Star.BigOperators
/-! The upper and lower simple pole coefficients of the original rational
function, from actual finite colour products. -/
noncomputable section
open Complex Finset Polynomial
namespace AdS5CFT4.Localization.OneBox

def colourTerm{N:ℕ}(a:Fin N→ℝ)(i:Fin N):ℂ:=∏j∈univ.erase i,ratio 0 (a j-a i)

theorem ratio_zero_conj(d:ℝ):ratio 0 (-d)=star (ratio 0 d):=by
  unfold ratio
  change _ = (starRingEnd ℂ) _
  simp [ofReal_neg,_root_.map_div, map_pow, map_add, map_mul, Complex.conj_I, map_ofNat]
  have E:(-(d:ℂ)+Complex.I)^2=((d:ℂ)-Complex.I)^2:=by ring
  rw [E]
  congr 1
  ring

theorem ratio_zero(d:ℝ):ratio 0 d=(((d:ℂ)+Complex.I)^2)*((d:ℂ)⁻¹)*(((d:ℂ)+2*Complex.I)⁻¹):=by
  unfold ratio
  simp [div_eq_mul_inv,mul_inv_rev]
  ring

theorem nodalWeight_upper{N:ℕ}(a:Fin N→ℝ)(i:Fin N):
    Lagrange.nodalWeight univ (pole a) (Sum.inl i)=
       (2*Complex.I)⁻¹*(∏j∈univ.erase i,((a i-a j:ℝ):ℂ)⁻¹)*
         (∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)+2*Complex.I)⁻¹):=by
  unfold Lagrange.nodalWeight
  rw [←Fintype.prod_ite_mem]
  rw [Fintype.prod_sum_type]
  simp only [mem_erase, mem_univ,and_true,ne_eq,Sum.inl.injEq,Sum.inr_ne_inl,not_false_eq_true,ite_true]
  rw [show (fun j:Fin N↦ if j≠i then (pole a (Sum.inl i)-pole a (Sum.inl j))⁻¹ else 1)=
      (fun j:Fin N↦ if j∈univ.erase i then (pole a (Sum.inl i)-pole a (Sum.inl j))⁻¹ else 1) by
      funext; simp]
  rw [Fintype.prod_ite_mem]
  rw [←prod_erase_mul _ _ (mem_univ i)]
  simp_rw [pole]
  have E:∀j:Fin N,(a i:ℂ)+Complex.I-((a j:ℂ)+Complex.I)=((a i-a j:ℝ):ℂ):=by
    intro;push_cast;ring
  have F:∀j:Fin N,(a i:ℂ)+Complex.I-((a j:ℂ)-Complex.I)=((a i-a j:ℝ):ℂ)+2*Complex.I:=by
    intro;push_cast;ring
  simp_rw [E,F]
  simp only [sub_self,ofReal_zero,zero_add]
  ring

theorem nodalWeight_lower{N:ℕ}(a:Fin N→ℝ)(i:Fin N):
    Lagrange.nodalWeight univ (pole a) (Sum.inr i)=
       (-(2*Complex.I))⁻¹*(∏j∈univ.erase i,((a i-a j:ℝ):ℂ)⁻¹)*
         (∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)-2*Complex.I)⁻¹):=by
  unfold Lagrange.nodalWeight
  rw [←Fintype.prod_ite_mem]
  rw [Fintype.prod_sum_type]
  simp only [mem_erase,mem_univ,and_true,ne_eq,Sum.inr.injEq,Sum.inl_ne_inr,not_false_eq_true,ite_true]
  rw [show (fun j:Fin N↦ if j≠i then (pole a (Sum.inr i)-pole a (Sum.inr j))⁻¹ else 1)=
      (fun j:Fin N↦ if j∈univ.erase i then (pole a (Sum.inr i)-pole a (Sum.inr j))⁻¹ else 1) by
      funext; simp]
  rw [Fintype.prod_ite_mem]
  rw [←prod_erase_mul _ _ (mem_univ i)]
  simp_rw [pole]
  have E:∀j:Fin N,(a i:ℂ)-Complex.I-((a j:ℂ)-Complex.I)=((a i-a j:ℝ):ℂ):=by
    intro;push_cast;ring
  have F:∀j:Fin N,(a i:ℂ)-Complex.I-((a j:ℂ)+Complex.I)=((a i-a j:ℝ):ℂ)-2*Complex.I:=by
    intro;push_cast;ring
  simp_rw [E,F]
  simp only [sub_self,ofReal_zero,zero_sub]
  ring

theorem numerator_upper{N:ℕ}(a:Fin N→ℝ)(i:Fin N):
    (numerator a).eval (pole a (Sum.inl i))=∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)+Complex.I)^2:=by
  rw [numerator_eval,←prod_erase_mul _ _ (mem_univ i)]
  simp_rw [pole]
  have E:∀j:Fin N,(a i:ℂ)+Complex.I-(a j:ℂ)=((a i-a j:ℝ):ℂ)+Complex.I:=by
    intro;push_cast;ring
  simp [E,Complex.I_sq]

theorem numerator_lower{N:ℕ}(a:Fin N→ℝ)(i:Fin N):
    (numerator a).eval (pole a (Sum.inr i))=∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)-Complex.I)^2:=by
  rw [numerator_eval,←prod_erase_mul _ _ (mem_univ i)]
  simp_rw [pole]
  have E:∀j:Fin N,(a i:ℂ)-Complex.I-(a j:ℂ)=((a i-a j:ℝ):ℂ)-Complex.I:=by
    intro;push_cast;ring
  simp [E,Complex.I_sq]

theorem residue_upper{N:ℕ}(a:Fin N→ℝ)(i:Fin N):
    residue a (Sum.inl i)=(2*Complex.I)⁻¹*star (colourTerm a i):=by
  rw [residue,numerator_upper,nodalWeight_upper]
  unfold colourTerm
  rw [star_prod]
  simp_rw [←ratio_zero_conj,neg_sub,ratio_zero,prod_mul_distrib]
  ring

theorem residue_lower{N:ℕ}(a:Fin N→ℝ)(i:Fin N):
    residue a (Sum.inr i)=(-(2*Complex.I))⁻¹*colourTerm a i:=by
  rw [residue,numerator_lower,nodalWeight_lower]
  unfold colourTerm
  simp_rw [ratio_zero,prod_mul_distrib]
  have A:(∏j∈univ.erase i,(((a j-a i:ℝ):ℂ)+Complex.I)^2)=
      (∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)-Complex.I)^2):=by
    apply prod_congr rfl
    intro j J
    push_cast
    ring
  rw [A]
  have B:(∏j∈univ.erase i,((a i-a j:ℝ):ℂ)⁻¹)*
      (∏j∈univ.erase i,(((a i-a j:ℝ):ℂ)-2*Complex.I)⁻¹)=
      (∏j∈univ.erase i,((a j-a i:ℝ):ℂ)⁻¹)*
      (∏j∈univ.erase i,(((a j-a i:ℝ):ℂ)+2*Complex.I)⁻¹):=by
    rw [←prod_mul_distrib,←prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    set d:ℂ:=((a j-a i:ℝ):ℂ)
    have E:((a i-a j:ℝ):ℂ)=-d:=by dsimp [d];push_cast;ring
    rw [E,show -d-2*Complex.I= -(d+2*Complex.I) by ring]
    simp only [inv_neg,neg_mul_neg]
  rw [mul_assoc ((-(2*Complex.I))⁻¹),B]
  ring

#print axioms residue_upper
#print axioms residue_lower
end AdS5CFT4.Localization.OneBox
