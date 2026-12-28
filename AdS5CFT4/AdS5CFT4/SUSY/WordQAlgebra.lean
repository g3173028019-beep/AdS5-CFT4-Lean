import AdS5CFT4.SUSY.WordQSite
/-! The true summed odd differentials and positive
Hamiltonian on any finite tensor length. All off-diagonal
terms cancel by the derived Koszul prefix relation; the
same-site anticommutator is the actual singleton H.
Each physical central constraint, not just their sum,
commutes with the whole differential. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open scoped TensorProduct
open Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

theorem actual_word_odd_square(n:ℕ)(A:Op)(odd:parityOp*A= -(A*parityOp))(sq:A*A=0):
 wordOdd n A*wordOdd n A=0:=by
 unfold wordOdd
 rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 let Z:WOp n:=∑i:Fin n,∑j:Fin n,oddSite i A*oddSite j A
 change Z=0
 have H(i j:Fin n):oddSite i A*oddSite j A+oddSite j A*oddSite i A=0:=by
  by_cases E:i=j
  · subst j;rw [actual_same_slot,sq,site_zero,add_zero]
  · rw [actual_distinct_slot i j E A A odd odd,neg_add_cancel]
 have E:Z+Z=0:=by
  change (∑i:Fin n,∑j:Fin n,oddSite i A*oddSite j A)+
    (∑i:Fin n,∑j:Fin n,oddSite i A*oddSite j A)=0
  nth_rw 2 [Finset.sum_comm]
  rw [←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib,H,Finset.sum_const_zero]
 have F:(2:ℂ) • Z=0:=by rw [two_smul,E]
 exact (smul_eq_zero.mp F).resolve_left (by norm_num)

theorem wordQ_square(n:ℕ):wordQ n*wordQ n=0:=actual_word_odd_square n qOp parity_q q_square
theorem wordS_square(n:ℕ):wordS n*wordS n=0:=actual_word_odd_square n sOp parity_s s_square
theorem actual_word_anticomm(n:ℕ):
 wordQ n*wordS n+wordS n*wordQ n=wordH n:=by
 unfold wordQ wordS wordH wordOdd wordEven
 rw [Finset.sum_mul,Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 have H:(∑i:Fin n,∑j:Fin n,oddSite i sOp*oddSite j qOp)=
   ∑i:Fin n,∑j:Fin n,oddSite j sOp*oddSite i qOp:=Finset.sum_comm
 rw [H,←Finset.sum_add_distrib]
 simp_rw [←Finset.sum_add_distrib]
 have E(i j:Fin n):oddSite i qOp*oddSite j sOp+oddSite j sOp*oddSite i qOp=
   if i=j then site i hOp else 0:=by
  by_cases h:i=j
  · subst j
    rw [actual_same_slot,actual_same_slot,←site_add,h_anticomm,if_pos rfl]
  · rw [actual_distinct_slot i j h qOp sOp parity_q parity_s,neg_add_cancel,if_neg h]
 simp_rw [E]
 simp

theorem wordQ_h(n:ℕ):wordQ n*wordH n=wordH n*wordQ n:=by
 rw [←actual_word_anticomm]
 calc
  _=wordQ n*wordQ n*wordS n+wordQ n*wordS n*wordQ n:=by noncomm_ring
  _=wordQ n*wordS n*wordQ n+wordS n*(wordQ n*wordQ n):=by rw [wordQ_square];simp
  _=_:=by noncomm_ring
theorem wordS_h(n:ℕ):wordS n*wordH n=wordH n*wordS n:=by
 rw [←actual_word_anticomm]
 calc
  _=wordS n*wordQ n*wordS n+wordS n*wordS n*wordQ n:=by noncomm_ring
  _=wordQ n*(wordS n*wordS n)+wordS n*wordQ n*wordS n:=by rw [wordS_square];simp
  _=_:=by noncomm_ring

def wordCentral{n:ℕ}(j:Fin n):WOp n:=site j central
theorem wordCentral_q{n:ℕ}(j:Fin n):wordCentral j*wordQ n=wordQ n*wordCentral j:=by
 unfold wordCentral wordQ wordOdd
 rw [Finset.mul_sum,Finset.sum_mul]
 exact Finset.sum_congr rfl fun i _=>actual_slot_comm j i central qOp q_c parity_c.symm
theorem wordCentral_s{n:ℕ}(j:Fin n):wordCentral j*wordS n=wordS n*wordCentral j:=by
 unfold wordCentral wordS wordOdd
 rw [Finset.mul_sum,Finset.sum_mul]
 exact Finset.sum_congr rfl fun i _=>actual_slot_comm j i central sOp s_c parity_c.symm
theorem wordCentral_h{n:ℕ}(j:Fin n):wordCentral j*wordH n=wordH n*wordCentral j:=by
 rw [←actual_word_anticomm]
 calc
  _=(wordCentral j*wordQ n)*wordS n+(wordCentral j*wordS n)*wordQ n:=by noncomm_ring
  _=_:=by rw [wordCentral_q,wordCentral_s];noncomm_ring [wordCentral_q j,wordCentral_s j]

lemma actual_site_h_basis{n:ℕ}(j:Fin n)(p:WordOcc n):
 site j hOp (wordBasis n p)=(hEig (p j):ℂ) • wordBasis n p:=by
 rw [wordBasis_read]
 unfold site
 rw [PiTensorProduct.map_tprod]
 have E:(fun i=>slotFamily j hOp i (basis (p i)))=
    Function.update (fun i=>basis (p i)) j ((hEig (p j):ℂ) • basis (p j)):=by
  funext i
  by_cases h:i=j
  · subst i;simp [siteFamily_here,Function.update_self,h_read]
  · simp [siteFamily_else _ _ _ h,Function.update_of_ne h]
 rw [E,MultilinearMap.map_update_smul,Function.update_eq_self,RingHom.id_apply]
def wordGap{n:ℕ}(p:WordOcc n):ℕ:=∑j:Fin n,hEig (p j)
theorem actual_wordH_basis(n:ℕ)(p:WordOcc n):
 wordH n (wordBasis n p)=(wordGap p:ℂ) • wordBasis n p:=by
 unfold wordH wordEven wordGap
 simp only [LinearMap.sum_apply,actual_site_h_basis,←Finset.sum_smul,Nat.cast_sum]
theorem wordGap_zero{n:ℕ}(p:WordOcc n):wordGap p=0↔∀j,hEig (p j)=0:=by
 unfold wordGap;simp
#print axioms wordQ_square
#print axioms wordS_square
#print axioms actual_word_anticomm
#print axioms wordCentral_h
#print axioms actual_wordH_basis
#print axioms wordGap_zero
end AdS5CFT4.SUSY.Singleton.IndexDifferential
