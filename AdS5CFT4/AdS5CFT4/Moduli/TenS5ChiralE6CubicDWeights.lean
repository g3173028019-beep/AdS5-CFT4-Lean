import AdS5CFT4.Moduli.TenS5ChiralE6CubicSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix Real ChiralTTGeometry
open scoped Matrix BigOperators
lemma actual_orderZ_nonzero(a b:Axis)(h:orderZ a b≠0):a≠b:=by intro E;apply h;simp [orderZ,E]
lemma actual_crossZ_nonzero(g h:Pair15)(H:crossZ g h≠0):aOf g≠aOf h∧aOf g≠bOf h∧bOf g≠aOf h∧bOf g≠bOf h:=by
 unfold crossZ at H
 simp only [mul_ne_zero_iff] at H
 obtain ⟨⟨⟨A,B⟩,C⟩,D⟩:=H
 exact ⟨actual_orderZ_nonzero _ _ A,actual_orderZ_nonzero _ _ B,actual_orderZ_nonzero _ _ C,actual_orderZ_nonzero _ _ D⟩
/-- Nonzero ordered wedge³ slot contains six distinct axes, so its
actual D27 product is physical det D=1, not just inferred degree. -/
theorem actual_wedge_Dweights(d:Vec)(tp:∀i,0<d i)(dt:∏i:Axis,d i=1)(g h k:Pair15)(E:epsGaugeZ g h k≠0):Dweight d (.inl g)*Dweight d (.inl h)*Dweight d (.inl k)=1:=by
 have P:(crossZ g h≠0∧crossZ g k≠0)∧crossZ h k≠0:=by unfold epsGaugeZ at E;simpa only [mul_ne_zero_iff] using E
 obtain ⟨⟨A,B⟩,C⟩:=P
 obtain ⟨ag_ah,ag_bh,bg_ah,bg_bh⟩:=actual_crossZ_nonzero g h A
 obtain ⟨ag_ak,ag_bk,bg_ak,bg_bk⟩:=actual_crossZ_nonzero g k B
 obtain ⟨ah_ak,ah_bk,bh_ak,bh_bk⟩:=actual_crossZ_nonzero h k C
 have G:aOf g≠bOf g:=ne_of_lt (actual_pairs g).1
 have H:aOf h≠bOf h:=ne_of_lt (actual_pairs h).1
 have K:aOf k≠bOf k:=ne_of_lt (actual_pairs k).1
 let v:Axis→Axis:=![aOf g,bOf g,aOf h,bOf h,aOf k,bOf k]
 have I:Function.Injective v:=by
   intro x y J
   fin_cases x <;> fin_cases y <;> simp [v] at J ⊢
   all_goals first | contradiction | exact False.elim (by first | exact G J | exact G J.symm | exact H J | exact H J.symm | exact K J | exact K J.symm | exact ag_ah J | exact ag_ah J.symm | exact ag_bh J | exact ag_bh J.symm | exact bg_ah J | exact bg_ah J.symm | exact bg_bh J | exact bg_bh J.symm | exact ag_ak J | exact ag_ak J.symm | exact ag_bk J | exact ag_bk J.symm | exact bg_ak J | exact bg_ak J.symm | exact bg_bk J | exact bg_bk J.symm | exact ah_ak J | exact ah_ak J.symm | exact ah_bk J | exact ah_bk J.symm | exact bh_ak J | exact bh_ak J.symm | exact bh_bk J | exact bh_bk J.symm)
 let e:Axis≃Axis:=Equiv.ofBijective v ⟨I,Finite.injective_iff_surjective.mp I⟩
 have D:(∏i:Axis,d (v i))=1:=by
   calc
     _=∏i:Axis,d i:=Equiv.prod_comp e d
     _=1:=dt
 rw [actual_Dwedge d tp,actual_Dwedge d tp,actual_Dwedge d tp]
 calc _=∏i:Axis,d (v i):=by simp [v,Fin.prod_univ_succ];ring
      _=1:=D
lemma actual_mixed_Dlabels(g:Pair15)(u v:Axis×Fin 2)(h:dMixedZ g u v≠0):(aOf g=u.1∧bOf g=v.1)∨(aOf g=v.1∧bOf g=u.1):=by
 by_cases A:aOf g=u.1∧bOf g=v.1
 · exact Or.inl A
 by_cases B:aOf g=v.1∧bOf g=u.1
 · exact Or.inr B
 have E:deltaZ (aOf g) u.1*deltaZ (bOf g) v.1=0:=by
   by_cases T:aOf g=u.1
   · have H:bOf g≠v.1:=fun J=>A ⟨T,J⟩;simp [deltaZ,T,H]
   · simp [deltaZ,T]
 have D:deltaZ (aOf g) v.1*deltaZ (bOf g) u.1=0:=by
   by_cases T:aOf g=v.1
   · have H:bOf g≠u.1:=fun J=>B ⟨T,J⟩;simp [deltaZ,T,H]
   · simp [deltaZ,T]
 unfold dMixedZ at h;rw [E,D] at h;simp at h
/-- The actual lower-doublet contragredient weights cancel the
same two wedge factors, with either orientation. -/
theorem actual_mixed_Dweights(d:Vec)(tp:∀i,0<d i)(g:Pair15)(u v:Axis×Fin 2)(h:dMixedZ g u v≠0):Dweight d (.inl g)*Dweight d (.inr u)*Dweight d (.inr v)=1:=by
 rw [actual_Dwedge d tp,actual_Dvec d tp,actual_Dvec d tp]
 rcases actual_mixed_Dlabels g u v h with ⟨A,B⟩|⟨A,B⟩ <;>rw [←A,←B] <;>field_simp [(tp _).ne'] <;>ring
theorem actual_nonzero_Dweights(d:Vec)(tp:∀i,0<d i)(dt:∏i:Axis,d i=1)(i j k:Idx)(H:dSymbolZ i j k≠0):Dweight d i*Dweight d j*Dweight d k=1:=by
 cases i with
 | inl g=>cases j with
   | inl h=>cases k with
     | inl k=>exact actual_wedge_Dweights d tp dt g h k H
     | inr v=>simp [dSymbolZ] at H
   | inr u=>cases k with
     | inl k=>simp [dSymbolZ] at H
     | inr v=>exact actual_mixed_Dweights d tp g u v H
 | inr u=>cases j with
   | inl g=>cases k with
     | inl k=>simp [dSymbolZ] at H
     | inr v=>simpa only [mul_comm,mul_left_comm,mul_assoc] using actual_mixed_Dweights d tp g u v H
   | inr v=>cases k with
     | inl g=>simpa only [mul_comm,mul_left_comm,mul_assoc] using actual_mixed_Dweights d tp g u v H
     | inr w=>simp [dSymbolZ] at H
#print axioms actual_wedge_Dweights
#print axioms actual_mixed_Dweights
#print axioms actual_nonzero_Dweights
end AdS5CFT4.Moduli.ChiralE6
