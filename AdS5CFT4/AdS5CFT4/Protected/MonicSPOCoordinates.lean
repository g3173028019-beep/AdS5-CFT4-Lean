import AdS5CFT4.Protected.ActualInvariantCoordinates
import AdS5CFT4.Protected.SingleParticleMultiSpan

/-! The measured monic single-particle projection is a triangular
change of the *actual* traceless matrix trace generators: its
residual lies in the true same-charge multipart trace span, whose
every factor has strictly smaller positive degree. This includes
all finite-rank relations, not a formal independent trace ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr centerDeriv)
open AdS5CFT4.Protected.PolynomialTriangular
open scoped Classical

def invWord(N:ℕ)(ks:List ℕ)(hp:∀k∈ks,0<k):matrixInv N:=
 ⟨word N ks,(gram_is_invariant _ (word_mem_gram N ks.sum ks hp rfl)).2⟩

theorem inv_word_coord(r:ℕ)(ks:List ℕ)(hp:∀k∈ks,0<k):
 invCoord r (invWord (r+1) ks hp)=(ks.map (powerCoord r)).prod:=by
 induction ks with
 | nil=>
   have H:invWord (r+1) [] hp=1:=by apply Subtype.ext;rfl
   rw [H,map_one];rfl
 | cons a ks IH=>
   have ha:0<a:=hp a (by simp)
   have H:invWord (r+1) (a::ks) hp=invTrace (r+1) a ha*invWord (r+1) ks (fun k hk=>hp k (by simp [hk])):=by
    apply Subtype.ext;rfl
   rw [H,map_mul,actual_power_coord,IH (fun k hk=>hp k (by simp [hk])),List.map_cons,List.prod_cons]

lemma all_parts_smaller(ks:List ℕ)(hp:∀k∈ks,0<k)(hl:2≤ks.length){x:ℕ}(hx:x∈ks):x<ks.sum:=by
 obtain ⟨a,b,rfl⟩:=List.append_of_mem hx
 cases a with
 | nil=>
   cases b with
   | nil=>simp at hl
   | cons y ys=>
     have P:=hp y (by simp)
     simp;omega
 | cons y ys=>
   have P:=hp y (by simp)
   simp;omega

lemma coordinate_multiword_lower(r q:ℕ)(hq:2≤q)(hN:q≤r+1)(ks:List ℕ)
 (hp:∀k∈ks,0<k)(hs:ks.sum=q)(hl:2≤ks.length):
 invCoord r (invWord (r+1) ks hp)∈lowPoly r (q-2):=by
 rw [inv_word_coord]
 have L:∀k∈ks,powerCoord r k∈lowPoly r (q-2):=by
  intro k hk
  have H:=all_parts_smaller ks hp hl hk
  rw [hs] at H
  exact lower_mono r (show k-1≤q-2 by omega) (power_coord_support r k (hp k hk) (by omega))
 clear hp hs hl
 induction ks with
 | nil=>simp
 | cons a ks IH=>
  rw [List.map_cons,List.prod_cons]
  exact (lowPoly r (q-2)).mul_mem (L a (by simp)) (IH (fun k hk=>L k (by simp [hk])))

def invLowerSpan(r q:ℕ):Submodule ℂ (matrixInv (r+1)):=
 (lowPoly r (q-2)).toSubmodule.comap (invCoord r).toLinearMap

lemma multiSpan_invLower(r q:ℕ)(hq:2≤q)(hN:q≤r+1):
 multiSpan (r+1) q≤(invLowerSpan r q).map (matrixInv (r+1)).val.toLinearMap:=by
 apply Submodule.span_le.mpr
 rintro F ⟨ks,hp,hs,hl,rfl⟩
 refine ⟨invWord (r+1) ks hp,?_,rfl⟩
 exact coordinate_multiword_lower r q hq hN ks hp hs hl

theorem actual_multi_coord_lower(r q:ℕ)(hq:2≤q)(hN:q≤r+1)(F:matrixInv (r+1))
 (HF:F.val∈multiSpan (r+1) q):invCoord r F∈lowPoly r (q-2):=by
 obtain ⟨W,hW,hWF⟩:=multiSpan_invLower r q hq hN HF
 have E:W=F:=Subtype.ext hWF
 rw [←E]
 exact hW

/-- The finite-rank monic SPO horizontal to every same-charge
multipart trace. Its charge is i+2, not i+1. -/
def actualParticle(r:ℕ)(i:Fin r):centeredInv (r+1):=
 ⟨projectedSingle (r+1) (i.val+2),(gram_is_invariant _ (projected_mem _ _)).2,
  projected_center_ground (by omega) (by omega)⟩

def actualInvParticle(r:ℕ)(i:Fin r):matrixInv (r+1):=
 Subalgebra.inclusion (centered_inv_le _) (actualParticle r i)

theorem actual_particle_triangular(r:ℕ)(i:Fin r):
 centeredCoord r (actualParticle r i)-C (leadingTrace r i)*X i∈lowPoly r i.val:=by
 let q:=i.val+2
 have hq:2≤q:=by dsimp[q];omega
 have hN:q≤r+1:=by dsimp[q];omega
 have R: (invTrace (r+1) q (by omega)-actualInvParticle r i).val∈multiSpan (r+1) q:=
  projection_residual_in_multi hN (by omega)
 have H:=actual_multi_coord_lower r q hq hN _ R
 rw [map_sub,actual_power_coord] at H
 have E:invCoord r (actualInvParticle r i)=centeredCoord r (actualParticle r i):=rfl
 rw [E] at H
 change powerCoord r (i.val+2)-centeredCoord r (actualParticle r i)∈lowPoly r (i.val+2-2) at H
 rw [Nat.add_sub_cancel] at H
 have J:=(lowPoly r i.val).sub_mem (actual_trace_triangular r i) H
 convert J using 1
 ring

def spoEval(r:ℕ):Poly r→ₐ[ℂ]centeredInv (r+1):=aeval (actualParticle r)
def spoCoordEval(r:ℕ):Poly r→ₐ[ℂ]Poly r:=(centeredCoord r).comp (spoEval r)

lemma spo_coord_eval(r:ℕ):spoCoordEval r=aeval (fun i=>centeredCoord r (actualParticle r i)):=by
 apply MvPolynomial.algHom_ext
 intro i
 simp [spoCoordEval,spoEval]

theorem actual_spo_coord_bijective(r:ℕ):Function.Bijective (spoCoordEval r):=by
 rw [spo_coord_eval]
 exact triangular_bijective r _ (leadingTrace r) (leading_trace_nonzero r) (actual_particle_triangular r)

theorem actual_spo_ring_bijective(r:ℕ):Function.Bijective (spoEval r):=by
 constructor
 · intro F G H
   apply (actual_spo_coord_bijective r).1
   rw [spoCoordEval,AlgHom.comp_apply,AlgHom.comp_apply,H]
 · intro F
   obtain ⟨P,hP⟩:∃P,spoCoordEval r P=centeredCoord r F:=(actual_spo_coord_bijective r).2 _
   exact ⟨P,centered_coord_injective r hP⟩

/-- Entire actual traceless invariant polynomial ring, freely generated
by the measured monic single-particle SPOs of charges 2,…,N.
This is an algebra isomorphism, not an orthogonal Fock-space claim. -/
def actualSPORingEquiv(r:ℕ):Poly r≃ₐ[ℂ]centeredInv (r+1):=
 AlgEquiv.ofBijective (spoEval r) (actual_spo_ring_bijective r)

theorem actual_spo_variable(r:ℕ)(i:Fin r):
 (actualSPORingEquiv r (X i)).val=projectedSingle (r+1) (i.val+2):=by
 change (spoEval r (X i)).val=_
 rw [spoEval,aeval_X]
 rfl

#print axioms actual_multi_coord_lower
#print axioms actual_particle_triangular
#print axioms actual_spo_ring_bijective
#print axioms actual_spo_variable
end AdS5CFT4.Protected.SingleParticle
