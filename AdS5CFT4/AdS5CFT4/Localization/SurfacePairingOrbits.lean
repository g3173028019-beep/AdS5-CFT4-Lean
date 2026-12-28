import AdS5CFT4.Localization.SurfacePairingColor
/-! Each fixed-point-free involution has exactly two actual points
per orbit; the independent dimension Euler theorem thus bounds
the number of color orbits of an even cyclic trace by k+1. -/
noncomputable section
open Finset
open scoped Classical
namespace AdS5CFT4.Localization.SurfacePairing
open AdS5CFT4.Protected.ColorLoops
open SurfaceWishart (rowPerm planar_bound)

lemma same_pair{q:ℕ}(p:Pairing q)(i j:Fin q):p.val.SameCycle i j↔j=i∨j=p.val i:=by
  constructor
  · intro H
    obtain ⟨m,rfl⟩:=H.exists_nat_pow_eq
    clear H
    induction m with
    |zero=>left;rfl
    |succ m ih=>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with E|E
      · right;rw [E]
      · left;rw [E,p.property.1]
  · rintro (rfl|rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · simp;exact Equiv.Perm.SameCycle.rfl
lemma orbit_two{q:ℕ}(p:Pairing q)(a:Orbits p.val):
    Fintype.card {i:Fin q//Quotient.mk (Equiv.Perm.SameCycle.setoid p.val) i=a}=2:=by
  obtain ⟨i,rfl⟩:=Quotient.mk_surjective a
  rw [Fintype.card_subtype]
  have E:(univ.filter (fun j:Fin q↦Quotient.mk (Equiv.Perm.SameCycle.setoid p.val) j=Quotient.mk _ i))={i,p.val i}:=by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro H
      exact (same_pair p i j).mp ((Quotient.exact H).symm)
    · intro H
      exact Quotient.sound (((same_pair p i j).mpr H).symm)
  rw [E,card_insert_of_notMem (by simp [Ne.symm (p.property.2 i)]),card_singleton]
theorem cycles_pair{q:ℕ}(p:Pairing q):q=2*cycles p.val:=by
  have E:=Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (Equiv.Perm.SameCycle.setoid p.val)))
  rw [Fintype.card_sigma,Fintype.card_fin] at E
  simp_rw [orbit_two p,sum_const,card_univ,nsmul_eq_mul] at E
  change cycles p.val*2=q at E
  omega
theorem even_bound{ k:ℕ}(K:0<k)(p:Pairing (2*k)):cycles (rowPerm (2*k) p.val)≤k+1:=by
  have A:=planar_bound (by omega:0<2*k) p.val
  have B:=cycles_pair p
  omega
#print axioms cycles_pair
#print axioms even_bound
end AdS5CFT4.Localization.SurfacePairing
