import AdS5CFT4.Perturbative.CorrelatorNullTripleOrbitSlots

/-! The actual S7 sum of the original three-loop numerator, divided
by its independently measured multiplicity 20. Rotation and reversal
of the five-cycle do not modify the physical distance monomial. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
open Finset

def cycleProduct (W:Fin 7→Fin 7→ℂ)(f:Fin 5→Fin 7):ℂ:=
  W (f 0) (f 1)*W (f 1) (f 2)*W (f 2) (f 3)*W (f 3) (f 4)*W (f 4) (f 0)

theorem cycle_invariant (W:Fin 7→Fin 7→ℂ)(S:∀i j,W i j=W j i)
    (f:Fin 5→Fin 7)(s:Fin 5)(r:Bool):
    cycleProduct W (fun i=>f (cycleSlot s r i))=cycleProduct W f:=by
  unfold cycleProduct
  fin_cases s <;>cases r <;>norm_num [cycleSlot,show -(1:Fin 5)=4 by decide,show -(2:Fin 5)=3 by decide,show -(3:Fin 5)=2 by decide,show -(4:Fin 5)=1 by decide] <;>
    (try simp only [show -(1:Fin 5)=4 by decide,show -(2:Fin 5)=3 by decide,show -(3:Fin 5)=2 by decide,show -(4:Fin 5)=1 by decide]) <;>
    (try simp only [S (f 0) (f 4),S (f 4) (f 3),S (f 3) (f 2),
      S (f 2) (f 1),S (f 1) (f 0)]) <;>ring

def originalNumer(W:Fin 7→Fin 7→ℂ)(p:Equiv.Perm (Fin 7)):ℂ:=
  W (p 0) (p 1)^2*cycleProduct W (fun i=>p (slot (.inr i)))

def repCycle(a:Fin 21)(b:Fin 12)(i:Fin 5):Fin 7:=pairRow a (slot (.inr (cycleRow b i)))

def repNumer(W:Fin 7→Fin 7→ℂ)(a:Fin 21)(b:Fin 12):ℂ:=
  W (pairRow a 0) (pairRow a 1)^2*cycleProduct W (repCycle a b)

theorem decoded_numer (W:Fin 7→Fin 7→ℂ)(S:∀i j,W i j=W j i)(p:Param):
    originalNumer W (decode p)=repNumer W p.1 p.2.1:=by
  unfold originalNumer repNumer
  have C:(fun i=>decode p (slot (.inr i)))=
      (fun i=>repCycle p.1 p.2.1 (cycleSlot p.2.2.2.1 p.2.2.2.2 i)):=by
    funext i;rw [decode_cycle];rfl
  rw [C,cycle_invariant W S]
  rw [←slot_first,←slot_second,decode_first,decode_first]
  cases H:p.2.2.1
  · simp [swapSlot,H,slot_first,slot_second]
  · rw [show swapSlot true 0=1 by rfl,
      show swapSlot true 1=0 by rfl]
    simp only [slot_first,slot_second,S (pairRow p.1 1) (pairRow p.1 0)]

def literalOrbit (W:Fin 7→Fin 7→ℂ):ℂ:=
    (1/20)*∑p:Equiv.Perm (Fin 7),originalNumer W p

theorem actual_orbit (W:Fin 7→Fin 7→ℂ)(S:∀i j,W i j=W j i):
    literalOrbit W=∑a:Fin 21,∑b:Fin 12,repNumer W a b:=by
  unfold literalOrbit
  rw [←Fintype.sum_equiv decodeEquiv (fun p:Param=>originalNumer W (decode p)) _ (fun _=>rfl)]
  simp_rw [decoded_numer W S,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  have T (x:ℂ):2*(5*(2*x))=20*x:=by ring
  (try simp_rw [T])
  (try simp_rw [←mul_sum])
  ring

#print axioms cycle_invariant
#print axioms actual_orbit
end AdS5CFT4.Perturbative.CorrelatorNullTriple
