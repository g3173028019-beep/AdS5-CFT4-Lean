import AdS5CFT4.SUSY.USp8PrimitiveCharacter
import Mathlib.RingTheory.Polynomial.Vieta
/-! Compute the actual primitive character in elementary-symmetric
characters of the two four-dimensional blocks. These are Laurent
characters for reciprocal paired weights; no labels or dimension
tables are used to evaluate the original exterior trace. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Set Set.powersetCard Polynomial
def poly4(b:Fin 4→ℂ):ℂ[X]:=∏i:Fin 4,(X+Polynomial.C (b i))
def poly8(a:I8→ℂ):ℂ[X]:=∏i:I8,(X+Polynomial.C (a i))
def eplus(a:I8→ℂ)(k:ℕ):ℂ:=(poly4 (fun i=>a (p i))).coeff (4-k)
def eminus(a:I8→ℂ)(k:ℕ):ℂ:=(poly4 (fun i=>a (m i))).coeff (4-k)
lemma poly_split(a:I8→ℂ):poly8 a=poly4 (fun i=>a (p i))*poly4 (fun i=>a (m i)):=by
 unfold poly8 poly4
 exact Fin.prod_univ_add (fun i:Fin (4+4)=>X+Polynomial.C (a i))
lemma poly4_bound(b:Fin 4→ℂ):(poly4 b).natDegree≤4:=by
 unfold poly4
 have H:=Polynomial.natDegree_prod_le (Finset.univ:Finset (Fin 4)) (fun i=>X+Polynomial.C (b i))
 simpa [natDegree_X_add_C] using H
lemma coeff_large(b:Fin 4→ℂ)(k:ℕ)(h:4<k):(poly4 b).coeff k=0:=
 Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (poly4_bound b) h)
lemma coeff_top(b:Fin 4→ℂ):(poly4 b).coeff 4=1:=by
 unfold poly4
 have H:=Finset.prod_X_add_C_coeff (Finset.univ:Finset (Fin 4)) b (k:=4) (by simp)
 simpa using H
theorem occupation_coeff(a:I8→ℂ)(k:ℕ)(h:k≤8):
 (∑s:powersetCard I8 k,gWeight a s)=(poly8 a).coeff (8-k):=by
 unfold poly8
 have H:=Finset.prod_X_add_C_coeff (Finset.univ:Finset I8) a (k:=8-k) (by simp)
 rw [Finset.card_univ,Fintype.card_fin,Nat.sub_sub_self h] at H
 rw [H]
 unfold gWeight
 exact (Finset.sum_subtype (Finset.univ.powersetCard k : Finset (Finset I8)) (fun s=>Finset.mem_powersetCard_univ) (fun t=>∏i∈t,a i)).symm
lemma actual_coeff_zero(a:I8→ℂ):(poly8 a).coeff 8=1:=by
 rw [poly_split,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ,coeff_large,coeff_top]
lemma actual_coeff_one(a:I8→ℂ):(poly8 a).coeff 7=eplus a 1+eminus a 1:=by
 rw [poly_split,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ,coeff_large,coeff_top,eplus,eminus] <;> ring
lemma actual_coeff_two(a:I8→ℂ):
 (poly8 a).coeff 6=eplus a 2+eplus a 1*eminus a 1+eminus a 2:=by
 rw [poly_split,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ,coeff_large,coeff_top,eplus,eminus] <;> ring
lemma actual_coeff_three(a:I8→ℂ):
 (poly8 a).coeff 5=eplus a 3+eplus a 2*eminus a 1+eplus a 1*eminus a 2+eminus a 3:=by
 rw [poly_split,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ,coeff_large,coeff_top,eplus,eminus] <;> ring
lemma actual_coeff_four(a:I8→ℂ):
 (poly8 a).coeff 4=eplus a 4+eplus a 3*eminus a 1+eplus a 2*eminus a 2+eplus a 1*eminus a 3+eminus a 4:=by
 rw [poly_split,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ,coeff_large,coeff_top,eplus,eminus] <;> ring
theorem branch27(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1):
 LinearMap.trace ℂ (primitive 0) (primitiveTorus a hp 0)=
 eplus a 2+(eplus a 1*eminus a 1-1)+eminus a 2:=by
 rw [maximal_characters a hp 0 (by decide),occupation_coeff a _ (by decide),occupation_coeff a _ (by decide)]
 change (poly8 a).coeff 6-(poly8 a).coeff 8=_
 rw [actual_coeff_two,actual_coeff_zero]
 ring
theorem branch48(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1):
 LinearMap.trace ℂ (primitive 1) (primitiveTorus a hp 1)=
 eplus a 3+(eplus a 2*eminus a 1-eplus a 1)+(eplus a 1*eminus a 2-eminus a 1)+eminus a 3:=by
 rw [maximal_characters a hp 1 (by decide),occupation_coeff a _ (by decide),occupation_coeff a _ (by decide)]
 change (poly8 a).coeff 5-(poly8 a).coeff 7=_
 rw [actual_coeff_three,actual_coeff_one]
 ring
theorem branch42(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1):
 LinearMap.trace ℂ (primitive 2) (primitiveTorus a hp 2)=
 eplus a 4+(eplus a 3*eminus a 1-eplus a 2)+(eplus a 2*eminus a 2-eplus a 1*eminus a 1)+
 (eplus a 1*eminus a 3-eminus a 2)+eminus a 4:=by
 rw [maximal_characters a hp 2 (by decide),occupation_coeff a _ (by decide),occupation_coeff a _ (by decide)]
 change (poly8 a).coeff 4-(poly8 a).coeff 6=_
 rw [actual_coeff_four,actual_coeff_two]
 ring
#print axioms branch27
#print axioms branch48
#print axioms branch42
end AdS5CFT4.SUSY.USp8
