import AdS5CFT4.Protected.IIBFirstMassiveChiralBlocks
import Mathlib.Data.Finset.Sort

/-! Actual Clifford products on the transverse sixteen-dimensional
spinor. Conjugation by a Hermitian unit gamma measures the parity
of all *other* factors, including repeated factors before any
antisymmetrization. This gives genuine product trace orthogonality
without brute-force matrix evaluation of thousands of entries. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix Finset
open AdS5CFT4.SUSY.IIBSpin (S16 M16)
open scoped Classical

def word : List I8→M16
 | []=>1
 | j::l=>gamma8 j*word l
def antiCount(i:I8):List I8→ℕ
 | []=>0
 | j::l=>(if i=j then 0 else 1)+antiCount i l

lemma conj_multiplicative(i:I8)(A B:M16):
 gamma8 i*(A*B)*gamma8 i=(gamma8 i*A*gamma8 i)*(gamma8 i*B*gamma8 i):=by
 rw [show (gamma8 i*A*gamma8 i)*(gamma8 i*B*gamma8 i)=gamma8 i*A*(gamma8 i*gamma8 i)*B*gamma8 i by noncomm_ring,square8,mul_one]
 noncomm_ring
lemma gamma_conjugation(i j:I8):gamma8 i*gamma8 j*gamma8 i=(if i=j then (1:ℂ) else -1) • gamma8 j:=by
 by_cases E:i=j
 · subst j;rw [if_pos rfl,square8,one_mul,one_smul]
 · have H:=cliff8 i j
   rw [if_neg E] at H
   have T:gamma8 i*gamma8 j= -(gamma8 j*gamma8 i):=eq_neg_of_add_eq_zero_left H
   rw [T,neg_mul,mul_assoc,square8,mul_one,if_neg E,neg_one_smul]

theorem conjugate_word(i:I8)(l:List I8):
 gamma8 i*word l*gamma8 i=(-1:ℂ)^(antiCount i l) • word l:=by
 induction l with
 | nil=>simp [word,antiCount,square8]
 | cons j l IH=>
   rw [word,conj_multiplicative,gamma_conjugation,IH,smul_mul_assoc,mul_smul_comm,smul_smul,antiCount,pow_add]
   by_cases E:i=j <;> simp [E]

theorem unit_word(l:List I8):(word l)ᴴ*word l=1:=by
 induction l with
 | nil=>simp [word]
 | cons j l IH=>
   rw [word,conjTranspose_mul,hermitian8]
   rw [show (word l)ᴴ*gamma8 j*(gamma8 j*word l)=(word l)ᴴ*(gamma8 j*gamma8 j)*word l by noncomm_ring,square8,mul_one,IH]

lemma conjugate_adjoint_word(i:I8)(l:List I8):
 gamma8 i*(word l)ᴴ*gamma8 i=(-1:ℂ)^(antiCount i l) • (word l)ᴴ:=by
 have H:=congrArg Matrix.conjTranspose (conjugate_word i l)
 simp only [conjTranspose_mul,hermitian8,conjTranspose_smul] at H
 have E:star ((-1:ℂ)^(antiCount i l))=(-1:ℂ)^(antiCount i l):=by simp
 rw [E] at H
 rw [←mul_assoc] at H
 exact H

lemma conjugate_pair(i:I8)(a b:List I8):
 gamma8 i*((word a)ᴴ*word b)*gamma8 i=(-1:ℂ)^(antiCount i a+antiCount i b) • ((word a)ᴴ*word b):=by
 rw [conj_multiplicative,conjugate_adjoint_word,conjugate_word,smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add]

lemma trace_conjugation(i:I8)(A:M16):Matrix.trace (gamma8 i*A*gamma8 i)=Matrix.trace A:=by
 rw [Matrix.trace_mul_comm (gamma8 i*A) (gamma8 i),←mul_assoc,square8,one_mul]
lemma conjugation_by_ninth_anticomm(i:I8):gamma8 i*ninth*gamma8 i= -ninth:=by
 have H:ninth*gamma8 i= -(gamma8 i*ninth):=eq_neg_of_add_eq_zero_left (ninth_anticomm i)
 rw [mul_assoc,H,mul_neg,←mul_assoc,square8,one_mul]
theorem trace_ninth_zero:Matrix.trace ninth=0:=by
 have H:=trace_conjugation (Sum.inl (0:Fin 4)) ninth
 rw [conjugation_by_ninth_anticomm,Matrix.trace_neg] at H
 linear_combination -H/2

lemma antiCount_with_count(i:I8)(l:List I8):antiCount i l+List.count i l=l.length:=by
 induction l with
 |nil=>simp [antiCount]
 |cons j l IH=>
  by_cases h:i=j
  · subst j;simp [antiCount]
    omega
  · simp [antiCount,h,Ne.symm h]
    omega

def blade(s:Finset I8):M16:=word s.toList

lemma antiCount_set(i:I8)(s:Finset I8):
 antiCount i s.toList=s.card-(if i∈s then 1 else 0):=by
 have H:=antiCount_with_count i s.toList
 rw [Finset.length_toList] at H
 by_cases e:i∈s
 · have E:List.count i s.toList=1:=List.count_eq_one_of_mem s.nodup_toList (Finset.mem_toList.mpr e)
   simp [E,e] at *
   omega
 · have E:List.count i s.toList=0:=List.count_eq_zero.mpr (fun t=>e (Finset.mem_toList.mp t))
   simpa [E,e] using H

#print axioms conjugate_pair
#print axioms unit_word
#print axioms trace_ninth_zero
#print axioms antiCount_set
end AdS5CFT4.Protected.IIBMassive
