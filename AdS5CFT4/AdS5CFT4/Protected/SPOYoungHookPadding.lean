import AdS5CFT4.Protected.SPOYoungHookResidues
/-! For J≤N, reducing the padded zero eigenvalues and corresponding
leading row to rank J preserves the exact hook support. This closes
the actual point-probe computation at every finite rank. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS5CFT4.Protected.SingleParticle (value)
open AdS5CFT4.Moduli.LLM.Edge (field)
open scoped Classical ComplexConjugate

lemma fill_succ{n:ℕ}(m:GNO (n+1))(i:Fin n):
 (fill m).val i.succ=(fill (tailYoung m)).val i+1:=by
 change m.val i.succ+(i.val+1)=m.val i.succ+i.val+1
 omega

lemma actual_sea_zero{n:ℕ}(m:GNO (n+1))(h:boxes m≤n):
 (fill m).val 0=0:=by simpa [fill] using leading_zero m h

lemma tail_range_iff{n:ℕ}(m:GNO (n+1))(h:boxes m≤n)(k:ℕ):
 k∈Set.range (fill (tailYoung m)).val ↔ k+1∈Set.range (fill m).val:=by
 constructor
 · rintro ⟨i,rfl⟩
   exact ⟨i.succ,fill_succ m i⟩
 · rintro ⟨i,H⟩
   induction i using Fin.cases with
   | zero=>rw [actual_sea_zero m h] at H;omega
   | succ i=>
     rw [fill_succ] at H
     exact ⟨i,by omega⟩

theorem hook_tail_iff{n J:ℕ}(h:J≤n)(m:GNO (n+1))(hm:boxes m=J):
 IsHook m J↔IsHook (tailYoung m) J:=by
 have hb:boxes m≤n:=hm ▸ h
 constructor
 · rintro ⟨a,ha,hA,H⟩
   have ha1:1≤a:=by omega
   refine ⟨a-1,by omega,by omega,fun k=>?_⟩
   rw [tail_range_iff m hb,H]
   omega
 · rintro ⟨a,ha,hA,H⟩
   refine ⟨a+1,by omega,by omega,fun k=>?_⟩
   cases k with
   | zero=>
     have E:0∈Set.range (fill m).val:=⟨0,actual_sea_zero m hb⟩
     simp [E]
   | succ k=>
     rw [←tail_range_iff m hb,H]
     omega

/-- Every finite measured Young state has root probe absolute
square exactly one if it is a genuine one-particle/hole hook and
zero otherwise, including collisions in the actual spectrum. -/
theorem actual_root_support{N J:ℕ}(hN:J≤N)(hJ:0<J)(m:GNO N)(hm:boxes m=J):
 conj (value N J (field m))*value N J (field m)=if IsHook m J then 1 else 0:=by
 induction N with
 | zero=>omega
 | succ n ih=>
   by_cases E:J=n+1
   · rw [E]
     have HJ:0<n+1:=Nat.succ_pos _
     rw [root_norm_sq HJ]
     simp only [base_hook_iff HJ m (hm.trans E)]
   · have H:J≤n:=by omega
     rw [actual_probe_tail H m hm,ih H (tailYoung m) ((tail_boxes m (hm ▸ H)).trans hm)]
     simp only [←hook_tail_iff H m hm]

#print axioms hook_tail_iff
#print axioms actual_root_support
end AdS5CFT4.Protected.SPOExact
