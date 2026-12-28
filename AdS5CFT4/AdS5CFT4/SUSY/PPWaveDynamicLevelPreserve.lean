import AdS5CFT4.SUSY.PPWaveDynamicTravelAlgebra
/-! The selected dynamical charge acts inside the physical
level-matched Hilbert subspace: it actually commutes with
the traveling number difference, not merely squares to H
on an unrelated subset. Same operator algebra as the
independent physical CAR and CCR. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open CompactMixed
set_option backward.isDefEq.respectTransparency false
lemma move_of_anti{N:ℕ}(A B:Op N)(h:anti A B=0)(v:Mix N):
 A (B v)= -B (A v):=by
 have E:=LinearMap.congr_fun h v
 change A (B v)+B (A v)=0 at E
 exact eq_neg_of_add_eq_zero_left E
lemma both_anti_comm{N:ℕ}(A B C:Op N)(hB:anti A B=0)(hC:anti A C=0):
 A*(B*C)=(B*C)*A:=by
 apply LinearMap.ext;intro v
 change A (B (C v))=B (C (A v))
 rw [move_of_anti A B hB,move_of_anti A C hC,map_neg,neg_neg]
lemma both_anti_occ{N:ℕ}(A B C:Op N)(hB:anti A B=0)(hC:anti A C=0):
 A*(anti B C)=(anti B C)*A:=by
 apply LinearMap.ext;intro v
 have L:=LinearMap.congr_fun (both_anti_comm A B C hB hC) v
 have R:=LinearMap.congr_fun (both_anti_comm A C B hC hB) v
 change A (B (C v))=B (C (A v)) at L
 change A (C (B v))=C (B (A v)) at R
 change A (B (C v)+C (B v))=B (C (A v))+C (B (A v))
 rw [map_add,L,R]
lemma self_left_occ{N:ℕ}(A B:Op N)(h:A*A=0):
 A*(anti A B)=(anti A B)*A:=by
 apply LinearMap.ext;intro v
 have L(w:Mix N):A (A w)=0:=LinearMap.congr_fun h w
 change A (A (B v)+B (A v))=A (B (A v))+B (A (A v))
 simp only [map_add,L,map_zero,zero_add,add_zero]
lemma self_right_occ{N:ℕ}(A B:Op N)(h:B*B=0):
 B*(anti A B)=(anti A B)*B:=by
 rw [anti_sym]
 exact self_left_occ B A h
lemma selS_own{N:ℕ}(s:Finset (Color N)):Ssel s*occSel s=occSel s*Ssel s:=by
 rw [←selST]
 exact self_left_occ _ _ (sSel_sq s)
lemma selT_own{N:ℕ}(s:Finset (Color N)):Tsel s*occSel s=occSel s*Tsel s:=by
 rw [←selST]
 exact self_right_occ _ _ (tSel_sq s)
lemma selS_other{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t):
 Ssel s*occSel t=occSel t*Ssel s:=by
 rw [←selST]
 exact both_anti_occ _ _ _ (sel_SS_cross s t) (sel_ST_disjoint s t h)
lemma selT_other{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t):
 Tsel s*occSel t=occSel t*Tsel s:=by
 rw [←selST]
 exact both_anti_occ _ _ _ (sel_TS_disjoint s t h) (sel_TT_cross s t)
lemma commute_linear{N:ℕ}(A B C D H:Op N)(a b:ℂ)
 (a1:A*H=H*A)(a2:B*H=H*B)(a3:C*H=H*C)(a4:D*H=H*D):
 (a • (A+B)+b • (C-D))*H=H*(a • (A+B)+b • (C-D)):=by
 apply LinearMap.ext;intro v
 simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,map_add,map_sub,map_smul]
 have E1:=LinearMap.congr_fun a1 v
 have E2:=LinearMap.congr_fun a2 v
 have E3:=LinearMap.congr_fun a3 v
 have E4:=LinearMap.congr_fun a4 v
 exact congrArg₂ (·+·) (congrArg (fun w=>a • w) (congrArg₂ (·+·) E1 E2))
    (congrArg (fun w=>b • w) (congrArg₂ (·-·) E3 E4))
theorem travel_occL{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t)(m k:ℝ):
 travelQ s t m k*occSel s=occSel s*travelQ s t m k:=by
 unfold travelQ plusCharge realCharge
 exact commute_linear _ _ _ _ _ _ _ (selS_own s) (selT_own s) (selS_other t s h.symm) (selT_other t s h.symm)
theorem travel_occR{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t)(m k:ℝ):
 travelQ s t m k*occSel t=occSel t*travelQ s t m k:=by
 unfold travelQ plusCharge realCharge
 exact commute_linear _ _ _ _ _ _ _ (selS_other s t h) (selT_other s t h) (selS_own t) (selT_own t)
theorem travel_P_comm{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t)(m k:ℝ):
 travelQ s t m k*travelP s t k=travelP s t k*travelQ s t m k:=by
 apply LinearMap.ext;intro v
 have L:=LinearMap.congr_fun (travel_occL s t h m k) v
 have R:=LinearMap.congr_fun (travel_occR s t h m k) v
 unfold travelP
 simp only [Module.End.mul_apply,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub]
 exact congrArg (fun w=>(k:ℂ) • w) (congrArg₂ (·-·) L R)
theorem maps_physical{N:ℕ}(s t:Finset (Color N))(h:Disjoint s t)(m k:ℝ)
 (v:Mix N)(hv:travelP s t k v=0):
 travelP s t k (travelQ s t m k v)=0:=by
 have E:=LinearMap.congr_fun (travel_P_comm s t h m k) v
 change travelQ s t m k (travelP s t k v)=travelP s t k (travelQ s t m k v) at E
 rw [hv,map_zero] at E
 exact E.symm
#print axioms maps_physical
#print axioms travel_P_comm
end AdS5CFT4.SUSY.PPWaveDynamical
