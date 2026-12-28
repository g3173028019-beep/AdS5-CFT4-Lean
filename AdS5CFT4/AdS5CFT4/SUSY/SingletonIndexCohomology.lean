import AdS5CFT4.SUSY.SingletonIndexHomotopy
/-! Actual algebraic Q-cohomology on the physical free singleton.
Every closed finite-support vector has a unique harmonic
representative, and the excluded coordinates lie in the true
image of Q, with an explicit finite-support homotopy. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
set_option backward.isDefEq.respectTransparency false
theorem h_norm(v:Fock):gram v (hOp v)=gram (qOp v) (qOp v)+gram (sOp v) (sOp v):=by
 rw [←h_anticomm,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,gram_add_right]
 rw [←(adj_symm q_adjoint v (sOp v)),←(q_adjoint v (qOp v))]
 abel
theorem harmonic_iff(v:Fock):hOp v=0↔qOp v=0∧sOp v=0:=by
 constructor
 · intro h
   have E:=congrArg Complex.re (h_norm v)
   have G:gram v 0=0:=(gramRight v).map_zero
   rw [h,G,Complex.zero_re,Complex.add_re] at E
   constructor
   · by_contra H
     have A:=gram_positive (qOp v) H
     have B:=gram_nonneg (sOp v)
     linarith
   · by_contra H
     have A:=gram_nonneg (qOp v)
     have B:=gram_positive (sOp v) H
     linarith
 · rintro ⟨hq,hs⟩
   rw [←h_anticomm,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,hq,hs,map_zero,map_zero,add_zero]
theorem proj_harmonic(v:Fock):hOp (hProj v)=0:=LinearMap.congr_fun proj_h_zero v
theorem proj_closed(v:Fock):qOp (hProj v)=0:=((harmonic_iff _).1 (proj_harmonic v)).1
theorem proj_exact_zero(v:Fock):hProj (qOp v)=0:=by
 have H:qOp*hProj=hProj*qOp:=diag_comm _ _ q_h_comm
 change (hProj*qOp) v=0
 rw [←H]
 exact proj_closed v
theorem closed_decomposition(v:Fock)(hq:qOp v=0):
 v=hProj v+qOp (sOp (hInv v)):=by
 have H:qOp*hInv=hInv*qOp:=diag_comm _ _ q_h_comm
 have C:qOp (hInv v)=0:=by
   change (qOp*hInv) v=0
   rw [H,Module.End.mul_apply,hq,map_zero]
 have E: hOp (hInv v)=v-hProj v:=LinearMap.congr_fun inv_identity v
 have T:=LinearMap.congr_fun h_anticomm (hInv v)
 change qOp (sOp (hInv v))+sOp (qOp (hInv v))=hOp (hInv v) at T
 rw [C,map_zero,add_zero,E] at T
 rw [T]
 abel
theorem physical_closed_decomposition(v:Fock)(hv:physical v)(hq:qOp v=0):
 physical (hProj v) ∧ hOp (hProj v)=0 ∧
 physical (sOp (hInv v)) ∧ v=hProj v+qOp (sOp (hInv v)):=by
 exact ⟨diag_preserves _ v hv,proj_harmonic v,
  s_preserves _ (diag_preserves _ v hv),closed_decomposition v hq⟩
theorem closed_exact_iff(v:Fock)(hv:physical v)(hq:qOp v=0):
 hProj v=0 ↔ ∃w:Fock,physical w∧qOp w=v:=by
 constructor
 · intro H
   refine ⟨sOp (hInv v),s_preserves _ (diag_preserves _ v hv),?_⟩
   have E:=closed_decomposition v hq
   rw [H,zero_add] at E
   exact E.symm
 · rintro ⟨w,hw,H⟩
   rw [←H,proj_exact_zero]
theorem harmonic_unique(v w:Fock)(hv:hOp v=0)(hw:hOp w=0)
 (h:∃u:Fock,qOp u=v-w):v=w:=by
 obtain ⟨u,hu⟩:=h
 have E:=congrArg hProj hu
 rw [proj_exact_zero,map_sub,h_zero_proj v hv,h_zero_proj w hw] at E
 exact sub_eq_zero.mp E.symm
def closedSpace:Submodule ℂ Fock:=physicalSpace ⊓ LinearMap.ker qOp
def exactSpace:Submodule ℂ Fock:=physicalSpace.map qOp
def harmonicSpace:Submodule ℂ Fock:=physicalSpace ⊓ LinearMap.ker hOp
theorem exact_le_closed:exactSpace≤closedSpace:=by
 intro v hv
 obtain ⟨w,hw,h⟩:=Submodule.mem_map.mp hv
 subst v
 refine ⟨q_preserves w hw,?_⟩
 change (qOp*qOp) w=0
 rw [q_square,LinearMap.zero_apply]
theorem harmonic_le_closed:harmonicSpace≤closedSpace:=by
 intro v hv
 exact ⟨hv.1,((harmonic_iff v).1 hv.2).1⟩
theorem closed_sum:closedSpace=harmonicSpace⊔exactSpace:=by
 apply le_antisymm
 · intro v hv
   have H:=physical_closed_decomposition v hv.1 hv.2
   rw [H.2.2.2]
   exact Submodule.add_mem_sup ⟨H.1,H.2.1⟩ (Submodule.mem_map.mpr ⟨_,H.2.2.1,rfl⟩)
 · exact sup_le harmonic_le_closed exact_le_closed
theorem harmonic_exact_intersection(v:Fock)(h:v∈harmonicSpace)(e:v∈exactSpace):v=0:=by
 obtain ⟨u,hu,E⟩:=Submodule.mem_map.mp e
 have T:=congrArg hProj E
 rw [proj_exact_zero,h_zero_proj v h.2] at T
 exact T.symm
#print axioms h_norm
#print axioms harmonic_iff
#print axioms physical_closed_decomposition
#print axioms closed_exact_iff
#print axioms harmonic_unique
#print axioms exact_le_closed
#print axioms closed_sum
#print axioms harmonic_exact_intersection
end AdS5CFT4.SUSY.Singleton.IndexDifferential
