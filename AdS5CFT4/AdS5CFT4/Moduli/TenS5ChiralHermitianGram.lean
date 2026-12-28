import AdS5CFT4.Moduli.TenS5ChiralHermitianDiagonal
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHermitianGram
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators
lemma complement_cancel(A:AData)(a b:Axis)(z:Axis×Axis)(hab:a≠b)(hz:z∈good a b):
 alpha A a z.1 z.2*alpha A b z.1 z.2+
 beta A a (other a b z).1 (other a b z).2*beta A b (other a b z).1 (other a b z).2=0:=by
 obtain ⟨_,_,C,D,U⟩:=actual_other a b z hab hz
 rw [alpha_read,alpha_read,beta_read,beta_read,C,D]
 calc _=((ordI a z.1 z.2*ordI b z.1 z.2:ℤ):ℝ)*A (code a z.1 z.2)*A (code b z.1 z.2)+
    ((hsign a (other a b z).1 (other a b z).2*hsign b (other a b z).1 (other a b z).2:ℤ):ℝ)*A (code b z.1 z.2)*A (code a z.1 z.2):=by push_cast;ring
      _=0:=by rw [U];push_cast;ring
lemma actual_gram_off(A:AData)(a b:Axis)(hab:a≠b):gram A a b=0:=by
 rw [actual_good_sum,sum_add_distrib]
 have P:(∑z∈good a b,beta A a z.1 z.2*beta A b z.1 z.2)=
   ∑z∈good a b,beta A a (other a b z).1 (other a b z).2*beta A b (other a b z).1 (other a b z).2:=by
  refine sum_bij' (fun z _=>other a b z) (fun z _=>other a b z)
   (fun z hz=>(actual_other a b z hab hz).1) (fun z hz=>(actual_other a b z hab hz).1)
   (fun z hz=>(actual_other a b z hab hz).2.1) (fun z hz=>(actual_other a b z hab hz).2.1) ?_
  intro z hz;rw [(actual_other a b z hab hz).2.1]
 rw [P,←sum_add_distrib]
 exact sum_eq_zero (fun z hz=>complement_cancel A a b z hab hz)
theorem actual_hermitian_gram(A:AData)(a b:Axis):gram A a b=mag2 A*delta a b:=by
 by_cases h:a=b
 · subst b;rw [actual_gram_diag];simp [delta]
 · rw [actual_gram_off A a b h];simp [delta,h]
#print axioms actual_gram_diag
#print axioms actual_other
#print axioms complement_cancel
#print axioms actual_gram_off
#print axioms actual_hermitian_gram
end AdS5CFT4.Moduli.ChiralHermitianGram
