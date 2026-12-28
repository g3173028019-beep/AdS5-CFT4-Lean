import AdS5CFT4.Perturbative.SL2TwoCoordinateWave
import AdS5CFT4.Perturbative.SL2GeneralABAMeasuredNorm
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Card

/-! An actual bijection between two-derivative occupation strings
and unordered pairs of sites, allowing double occupation. Bind the
coordinate wave to the previously measured arbitrary-site
singleton Bargmann Gram, not a postulated pair-coordinate norm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.TwoCoordinate
open Finset Complex
open AdS5CFT4.Perturbative.SL2.GeneralABA
set_option backward.isDefEq.respectTransparency false

def pairMultiset{L:ℕ}(s:Sym2 (Fin (L+1))):Multiset (Fin (L+1)):=(Sym2.equivMultiset _ s).val

theorem pairMultiset_card{L:ℕ}(s:Sym2 (Fin (L+1))):(pairMultiset s).card=2:=
  (Sym2.equivMultiset _ s).prop

def pairOcc{L:ℕ}(s:Sym2 (Fin (L+1))):Occ L 2:=
  ⟨fun i=>⟨(pairMultiset s).count i,
    (Multiset.count_le_card i (pairMultiset s)).trans_lt (by rw [pairMultiset_card];omega)⟩,
    by change (∑ i:Fin (L+1),(pairMultiset s).count i)=2
       rw [Multiset.sum_count_eq_card (fun i _=>mem_univ _),pairMultiset_card]⟩

theorem pair_values{L:ℕ}(s:Sym2 (Fin (L+1)))(i:Fin (L+1)):
    values (pairOcc s) i=(pairMultiset s).count i:=rfl

theorem pairOcc_injective(L:ℕ):Function.Injective (@pairOcc L):=by
  intro s t E
  apply (Sym2.equivMultiset _).injective
  apply Subtype.ext
  change pairMultiset s=pairMultiset t
  ext i
  exact congrArg (fun r:Occ L 2=>values r i) E

theorem pairOcc_surjective(L:ℕ):Function.Surjective (@pairOcc L):=by
  intro r
  let f:Fin (L+1)→₀ℕ:=Finsupp.equivFunOnFinite.symm (values r)
  let m:=f.toMultiset
  have C:∀i,m.count i=values r i:=by
    intro i;rw [Finsupp.count_toMultiset]
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (values r)) i
  have D:m.card=2:=by
    rw [←Multiset.sum_count_eq_card (s:=univ) (m:=m) (fun i _=>mem_univ _)]
    simp_rw [C]
    exact r.prop
  let s:Sym2 (Fin (L+1)):=(Sym2.equivMultiset _).symm ⟨m,D⟩
  refine ⟨s,?_⟩
  apply values_injective L 2
  funext i;rw [pair_values]
  have T:pairMultiset s=m:=by
    unfold pairMultiset s;rw [Equiv.apply_symm_apply]
  rw [T,C]

def pairOccEquiv(L:ℕ):Sym2 (Fin (L+1))≃Occ L 2:=
  Equiv.ofBijective pairOcc ⟨pairOcc_injective L,pairOcc_surjective L⟩

def actualPairRead(L n:ℕ):Sym2 (Fin (L+1))→ℂ:=
  Sym2.lift ⟨fun i j=>(physicalWave (L+1) n (ZMod.finEquiv (L+1) i) (ZMod.finEquiv (L+1) j):ℂ),
    by intro i j;exact congrArg Complex.ofReal (wave_symm n (ZMod.finEquiv (L+1) i) (ZMod.finEquiv (L+1) j))⟩

def actualPairWord(L n:ℕ)(s:Finset (Fin 4)):AdS5CFT4.SUSY.Singleton.IndexDifferential.WordFock (L+1):=
  measuredWord s (fun r=>actualPairRead L n ((pairOccEquiv L).symm r))

theorem actual_pair_word_norm(L n:ℕ)(s:Finset (Fin 4)):
    wordMeasuredNorm (actualPairWord L n s)=∑r:Sym2 (Fin (L+1)),Complex.normSq (actualPairRead L n r):=by
  unfold actualPairWord
  rw [actual_measured_word_norm]
  apply Fintype.sum_equiv (pairOccEquiv L).symm
  intro r
  rfl

#print axioms pairOcc_injective
#print axioms actual_pair_word_norm
end AdS5CFT4.Perturbative.SL2.TwoCoordinate
