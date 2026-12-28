import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! Finite-N three-complex-scalar commuting diagonal sector:
an exponent matrix of multidegree m has N labeled rows, each
a bounded triple of exponents. Actual Weyl permutations of the
rows are precisely equal multiplicity of each triple. An
occupancy of the triple (0,0,0) is included, so the length is
exactly N, with no premature stable-rank approximation.
This is the reduced commuting scalar sector, not a statement
about the entire interacting F-term scheme or 1/16-Q cohomology. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.MultiSym
abbrev Grade:=Fin 3→ℕ
abbrev Atom(m:Grade):Type:=(j:Fin 3)→Fin (m j+1)
abbrev Allocation(N:ℕ)(m:Grade):Type:={f:Fin N→Atom m // ∀j:Fin 3,(∑i:Fin N,(f i j).val)=m j}
abbrev Occupancy(N:ℕ)(m:Grade):Type:={k:Atom m→Fin (N+1) //
 (∑a:Atom m,(k a).val)=N ∧ ∀j:Fin 3,(∑a:Atom m,(k a).val*(a j).val)=m j}

open Classical
lemma fiber_sum {A B:Type*}[Fintype A][Fintype B][DecidableEq B](f:A→B)(w:B→ℕ):
 (∑i:A,w (f i))=∑b:B,Fintype.card {i:A // f i=b}*w b:=by
 let e:=Equiv.sigmaFiberEquiv f
 calc
  _=∑p:(Σb:B,{i:A // f i=b}),w (f (e p)):=(Equiv.sum_comp e _).symm
  _=∑b:B,∑i:{i:A // f i=b},w b:=by
   rw [Fintype.sum_sigma]
   apply Finset.sum_congr rfl;intro b hb
   apply Finset.sum_congr rfl;intro i hi
   exact congrArg w i.property
  _=_:=by simp [nsmul_eq_mul]

def multiplicity{N:ℕ}{m:Grade}(f:Fin N→Atom m)(a:Atom m):Fin (N+1) :=by
 refine ⟨Fintype.card {i:Fin N // f i=a},Nat.lt_succ_of_le ?_⟩
 simpa using Fintype.card_subtype_le (fun i:Fin N=>f i=a)
def occupancy {N:ℕ}{m:Grade}(f:Allocation N m):Occupancy N m:=by
 refine ⟨multiplicity f.val,?_,?_⟩
 · have E:=fiber_sum f.val (fun _=>1)
   simpa [multiplicity] using E.symm
 · intro j
   have E:=fiber_sum f.val (fun a=>(a j).val)
   simpa only [multiplicity] using E.symm.trans (f.property j)

def permute{N:ℕ}{m:Grade}(σ:Equiv.Perm (Fin N))(f:Allocation N m):Allocation N m where
 val:=fun i=>f.val (σ i)
 property j:= (Equiv.sum_comp σ (fun i=>(f.val i j).val)).trans (f.property j)

theorem same_orbit{N:ℕ}{m:Grade}(f g:Allocation N m):
 occupancy f=occupancy g↔∃σ:Equiv.Perm (Fin N),permute σ g=f:=by
 constructor
 · intro H
   have E(a:Atom m):Fintype.card {i:Fin N // f.val i=a}=Fintype.card {i:Fin N // g.val i=a}:=by
    simpa only [occupancy,multiplicity] using congrArg (fun k:Occupancy N m=>(k.val a).val) H
   let fibers(a:Atom m):{i:Fin N // f.val i=a}≃{i:Fin N // g.val i=a}:=
    Fintype.equivOfCardEq (E a)
   refine ⟨Equiv.ofFiberEquiv fibers,?_⟩
   apply Subtype.ext;funext i
   exact Equiv.ofFiberEquiv_map fibers i
 · rintro ⟨σ,hσ⟩
   apply Subtype.ext;funext a;apply Fin.ext
   change Fintype.card {i:Fin N // f.val i=a}=Fintype.card {i:Fin N // g.val i=a}
   rw [←hσ]
   exact Fintype.card_congr (σ.subtypeEquiv (fun _=>Iff.rfl))

def occIndex{N:ℕ}{m:Grade}(k:Occupancy N m):Fin N≃Σa:Atom m,Fin (k.val a).val:=
 Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sigma];simp [k.property.1])
def sigmaFstFiber{A:Type*}(D:A→Type*)(a:A):{p:Σb:A,D b // p.1=a}≃D a where
 toFun p:=p.property ▸ p.val.2
 invFun u:=⟨⟨a,u⟩,rfl⟩
 left_inv:=by rintro ⟨⟨b,u⟩,rfl⟩;rfl
 right_inv _:=rfl

def representative{N:ℕ}{m:Grade}(k:Occupancy N m):Allocation N m where
 val:=fun i=>(occIndex k i).1
 property j:=by
  have E:=Equiv.sum_comp (occIndex k) (fun p:Σa:Atom m,Fin (k.val a).val=>(p.1 j).val)
  rw [Fintype.sum_sigma] at E
  simpa [nsmul_eq_mul,k.property.2 j] using E

theorem occupancy_representative{N:ℕ}{m:Grade}(k:Occupancy N m):
 occupancy (representative k)=k :=by
 apply Subtype.ext;funext a;apply Fin.ext
 change Fintype.card {i:Fin N // (occIndex k i).1=a}=(k.val a).val
 let E: {i:Fin N // (occIndex k i).1=a} ≃ {p:Σb:Atom m,Fin (k.val b).val // p.1=a}:=
   (occIndex k).subtypeEquiv (fun _=>Iff.rfl)
 rw [Fintype.card_congr (E.trans (sigmaFstFiber (fun b=>Fin (k.val b).val) a)),Fintype.card_fin]

#print axioms same_orbit
#print axioms occupancy_representative
end AdS5CFT4.SUSY.MultiSym
