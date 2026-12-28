import AdS5CFT4.Protected.PlanarMonicMetric

/-! The first subleading color-loop defect is literally a single
 transposition. This is proved from the actual orbit quotient
 cardinal and a deleted representative, not from a diagram genus
 convention. In particular the equal-shape commutator loop has
 no first-order defect, because its permutation sign is even. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Equiv Finset
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.ColorLoops (cycles Orbits loopPerm)
open AdS5CFT4.Protected.Planar (cycles_le maximal_loops)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open scoped Classical

def loopDefect{p:ℕ}(s t r:TraceType p):ℕ:=p-cycles (loopPerm s t r)

lemma orbit_same{p:ℕ}(r:TraceType p)(i:Fin p):orbitOf r (r i)=orbitOf r i:=
 Quotient.sound (show r.SameCycle (r i) i from Equiv.Perm.SameCycle.rfl.apply_left)

theorem defect_one_swap{p:ℕ}(r:TraceType p)(h:p-cycles r=1):
 ∃i j:Fin p,i≠j∧r=Equiv.swap i j:=by
 have hne:r≠1:=by
  intro e
  have H:cycles r=p:=(maximal_loops r).2 e
  omega
 have U:∃i:Fin p,r i≠i:=by
  by_contra h0;push_neg at h0
  apply hne;apply Equiv.ext;intro i;exact h0 i
 obtain ⟨i,hi⟩:=U
 let j:=r i
 have hij:i≠j:=Ne.symm hi
 let D:Type:={k:Fin p // k≠j}
 let f:D→Orbits r:=fun k=>orbitOf r k.val
 have surj:Function.Surjective f:=by
  intro o
  obtain ⟨k,rfl⟩:=orbit_surj r o
  by_cases k0:k=j
  · subst k
    exact ⟨⟨i,hij⟩,(orbit_same r i).symm⟩
  · exact ⟨⟨k,k0⟩,rfl⟩
 have cardD:Fintype.card D=p-1:=by
  change Fintype.card {k:Fin p // k≠j}=p-1
  rw [Fintype.card_subtype_compl]
  simp
 have cards:Fintype.card D=Fintype.card (Orbits r):=by
  rw [cardD,←show cycles r=Fintype.card (Orbits r) by rfl]
  have H:=cycles_le r;omega
 have inj:Function.Injective f:=(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq cards) (f:=f)).mpr surj
 have J:r j=i:=by
  have hj:r j≠j:=by intro E;have H:r j=r i:=E;exact hij (r.injective H).symm
  have E:f ⟨r j,hj⟩=f ⟨i,hij⟩:=(orbit_same r j).trans (orbit_same r i)
  exact congrArg Subtype.val (inj E)
 refine ⟨i,j,hij,?_⟩
 apply Equiv.ext;intro k
 by_cases hki:k=i
 · subst k;rw [Equiv.swap_apply_left]
 · by_cases hkj:k=j
   · subst k;rw [Equiv.swap_apply_right,J]
   · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
     have H:r k≠j:=fun E=>hki (r.injective E)
     have E:f ⟨r k,H⟩=f ⟨k,hkj⟩:=orbit_same r k
     exact congrArg Subtype.val (inj E)

lemma loop_even{p:ℕ}(s r:TraceType p):Equiv.Perm.sign (loopPerm s s r)=1:=by
 unfold loopPerm
 simp only [map_mul,map_inv]
 calc _=(Equiv.Perm.sign r)⁻¹*Equiv.Perm.sign r*(Equiv.Perm.sign s*(Equiv.Perm.sign s)⁻¹):=by ac_rfl
      _=1:=by simp

theorem diagonal_no_defect_one{p:ℕ}(s r:TraceType p):loopDefect s s r≠1:=by
 intro h
 obtain ⟨i,j,hij,E⟩:=defect_one_swap _ h
 have H:=loop_even s r
 rw [E,Equiv.Perm.sign_swap hij] at H
 norm_num at H

#print axioms defect_one_swap
#print axioms diagonal_no_defect_one
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
