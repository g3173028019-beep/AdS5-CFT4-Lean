import AdS5CFT4.Protected.FiniteColorBPSUnitOPE
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed
open scoped Classical BigOperators
variable {K N m p q:ℕ}
lemma actual_pure_planar_mark(a:Fin (m+2)→Label K 0)(s:PN (m+2))(E:a∘s=a)(rev:Bool)(e:ScalarMark m):
 scalarMarkedRead (N:=N) true a s rev e=0:=by
 by_cases h:scalarRouteSelect true s rev e
 · unfold scalarMarkedRead
   rw [if_pos h,actual_planar_mark_direct s rev e h]
   let r:Fin (m+2):=(scalarMarkPair rev e).1
   let t:Fin (m+2):=(scalarMarkPair rev e).2
   change r=s t at h
   have A:a r=a t:=by rw [h];exact congrFun E t
   have SW:a∘Equiv.swap r t=a:=by
     funext i;change a (Equiv.swap r t i)=a i
     by_cases J:i=r
     · subst i;rw [Equiv.swap_apply_left];exact A.symm
     · by_cases L:i=t
       · subst i;rw [Equiv.swap_apply_right];exact A
       · rw [Equiv.swap_apply_of_ne_of_ne J L]
   have C:scalarMarkStep rev true s e=graphSwap s r t:=by
     change graphSwap (joinTarget s r t) r t=graphSwap s r t
     rw [adjacent_join s r t h]
   have R:reorderTrace s (Equiv.swap r t)=graphSwap s r t:=by apply Equiv.ext;intro i;rfl
   have G:=actual_scalar_trace_reorder (N:=N) a s (Equiv.swap r t)
   rw [SW,R] at G
   rw [C,G,sub_self]
 · simp [scalarMarkedRead,h]
lemma actual_pure_planar_col(a:Fin (m+2)→Label K 0)(s:PN (m+2))(E:a∘s=a):
 (∑t:PN (m+2),scalarMarkedCoeff true t s • permTrace (N:=N) a t)=0:=by
 rw [actual_scalar_coeff_read]
 simp_rw [actual_pure_planar_mark a s E]
 simp
lemma actual_pure_planar_packet(a:Fin (m+2)→Label K 0)(v:PN (m+2)→ℂ)(Q:∀s,s∉flavorStab a→v s=0):
 scalarFockPacket N a (scalarCoeffAct true v)=0:=by
 rw [actual_scalar_packet_read]
 apply sum_eq_zero;intro s _
 by_cases H:s∈flavorStab a
 · have E:a∘s=a:=H
   rw [actual_pure_planar_col a s E,smul_zero]
 · rw [Q s H,zero_smul]
lemma actual_orbit_pure_support(a:Fin (m+2)→Label K 0)(v:PN (m+2)→ℂ)(Q:∀s,s∉flavorStab a→v s=0)(s:PN (m+2))(Z:s∉flavorStab a):orbitAverage a v s=0:=by
 unfold orbitAverage
 have W:(∑k:Stab a,v (orbitConj k.val s))=0:=by
   apply sum_eq_zero;intro k _
   apply Q;intro B
   have R:k.val⁻¹*(orbitConj k.val s)*k.val=s:=by rw [orbitConj_read];group
   apply Z;rw [←R]
   exact (flavorStab a).mul_mem ((flavorStab a).mul_mem ((flavorStab a).inv_mem k.property) B) k.property
 rw [W,mul_zero]
lemma bps_block_preserves_flavor(s:P (p+1))(t:P (q+1)):bpsBlockPerm s t∈flavorStab (bpsBlockLabel p q):=by
 change bpsBlockLabel p q∘bpsBlockPerm s t=bpsBlockLabel p q
 funext i
 obtain ⟨j,rfl⟩:=(bpsBlockEq p q).surjective i
 cases j <;> simp [Function.comp_def,bpsBlockLabel,bpsBlockPerm]
lemma bps_block_pure_support(s:P (p+1))(t:P (q+1))(u:P (p+q+2))(Z:u∉flavorStab (bpsBlockLabel p q)):bpsBlockCoeff s t u=0:=by
 have H:u≠bpsBlockPerm s t:=by intro E;subst u;exact Z (bps_block_preserves_flavor s t)
 simp [bpsBlockCoeff,H]
theorem actual_bps_canonical_planar_zero(N:ℕ)(s:P (p+1))(t:P (q+1)):
 canonicalScalarPlanar N (bpsBlockLabel p q) (bpsBlockCoeff s t)=0:=by
 unfold canonicalScalarPlanar
 apply actual_pure_planar_packet
 exact actual_orbit_pure_support _ _ (bps_block_pure_support s t)
#print axioms actual_pure_planar_mark
#print axioms actual_orbit_pure_support
#print axioms actual_bps_canonical_planar_zero
end AdS5CFT4.Protected.MultiFlavorJM
