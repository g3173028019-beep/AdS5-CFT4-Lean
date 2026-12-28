import AdS5CFT4.Protected.SPOYoungHookPadding
import AdS5CFT4.Moduli.LLMTraceHops
/-! Every genuine hook is the unique sorted one-fermion raise from
the measured filled sea. This identifies the precise support of
the all-Young inverse metric sum without any assumed character law. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact
open Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open AdS4CFT3.D4FluxActualSchurSignedPowerTransition
open AdS4CFT3.D4FluxActualDressedAlternantPieri (raise)
open scoped Classical

def zeroYoung(N:ℕ):GNO N:=⟨fun _=>0,fun _ _ _=>le_rfl⟩
lemma zero_fill(N:ℕ):fill (zeroYoung N)=ground N:=by ext i;simp [fill,ground,zeroYoung]
lemma zero_boxes(N:ℕ):boxes (zeroYoung N)=0:=by simp [boxes,zeroYoung]

def Holes (N J:ℕ):= {a:Fin N // N≤a.val+J}

instance(N J:ℕ):Fintype (Holes N J):=inferInstanceAs (Fintype {a:Fin N // N≤a.val+J})

lemma hole_valid{N J:ℕ}(a:Holes N J):Valid (zeroYoung N) J a.val:=by
 unfold Valid
 intro i j E
 change shifted (zeroYoung N) J a.val i=shifted (zeroYoung N) J a.val j at E
 simp only [shifted,zero_fill,raise,ground] at E
 by_cases hi:i=a.val <;> by_cases hj:j=a.val
 · exact hi.trans hj.symm
 · rw [hi,if_pos rfl,if_neg hj] at E
   have H:=a.property
   have L:=j.isLt
   omega
 · rw [hj,if_neg hi,if_pos rfl] at E
   have H:=a.property
   have L:=i.isLt
   omega
 · simp [hi,hj] at E
   exact Fin.ext E

def hookYoung{N J:ℕ}(a:Holes N J):GNO N:=
 shiftedMagnetic (zeroYoung N) J a.val (hole_valid a)

lemma hook_label_charge{N J:ℕ}(a:Holes N J):boxes (hookYoung a)=J:=by
 have H:=momentum_shift (zeroYoung N) J a.val (hole_valid a)
 rw [←shift_fill,sum_occupied,sum_occupied,zero_boxes,zero_add] at H
 change boxes (hookYoung a)+staircase N=staircase N+J at H
 omega

def hookLabel{N J:ℕ}(a:Holes N J):Labels N J:=⟨hookYoung a,hook_label_charge a⟩

lemma hook_range{N J:ℕ}(a:Holes N J)(k:ℕ):
 k∈Set.range (fill (hookYoung a)).val↔(k<N∧k≠a.val.val)∨k=a.val.val+J:=by
 unfold hookYoung
 rw [shift_fill]
 change k∈Set.range (shifted (zeroYoung N) J a.val ∘ Tuple.sort (shifted (zeroYoung N) J a.val))↔_
 have E:Set.range (shifted (zeroYoung N) J a.val ∘ Tuple.sort (shifted (zeroYoung N) J a.val))=Set.range (shifted (zeroYoung N) J a.val):=by
  exact Function.Surjective.range_comp (Tuple.sort (shifted (zeroYoung N) J a.val)).surjective _
 rw [E]
 constructor
 · rintro ⟨i,rfl⟩
   by_cases hi:i=a.val
   · right;simp [shifted,zero_fill,raise,ground,hi]
   · left;simp [shifted,zero_fill,raise,ground,hi,i.isLt];exact fun h=>hi (Fin.ext h)
 · rintro (⟨hk,hka⟩|rfl)
   · refine ⟨⟨k,hk⟩,?_⟩
     have ne: (⟨k,hk⟩:Fin N)≠a.val:=fun h=>hka (congrArg Fin.val h)
     simp [shifted,zero_fill,raise,ground,ne]
   · exact ⟨a.val,by simp [shifted,zero_fill,raise,ground]⟩

theorem hook_at{N J:ℕ}(a:Holes N J):HookAt (hookYoung a) J a.val.val:=
 ⟨a.val.isLt,a.property,hook_range a⟩

lemma hook_unique{N J:ℕ}(a:Holes N J)(m:GNO N)(H:HookAt m J a.val.val):
 m=hookYoung a:=by
 apply (states N).injective
 apply Subtype.ext
 apply ((fill m).property.range_inj_of_wellFoundedLT (fill (hookYoung a)).property).mp
 ext k
 rw [H.2.2 k,hook_range a k]

theorem hookLabel_injective(N J:ℕ):Function.Injective (@hookLabel N J):=by
 intro a b e
 apply Subtype.ext
 apply Fin.ext
 by_contra H
 have E:hookYoung a=hookYoung b:=congrArg Subtype.val e
 have A:=hook_range a a.val.val
 have B:=hook_range b a.val.val
 have Z:a.val.val∈Set.range (fill (hookYoung b)).val:=B.mpr (Or.inl ⟨a.val.isLt,H⟩)
 rw [←E] at Z
 rcases A.mp Z with Z|Z
 · exact Z.2 rfl
 · have C:=a.property
   have D:=a.val.isLt
   omega

theorem hookLabel_range{N J:ℕ}(m:Labels N J):IsHook m.val J↔m∈Set.range (@hookLabel N J):=by
 constructor
 · rintro ⟨a,ha,hA,H⟩
   let i:Holes N J:=⟨⟨a,ha⟩,hA⟩
   exact ⟨i,Subtype.ext (hook_unique i m.val ⟨ha,hA,H⟩).symm⟩
 · rintro ⟨a,rfl⟩
   exact ⟨a.val.val,hook_at a⟩

#print axioms hook_at
#print axioms hookLabel_range
#print axioms hookLabel_injective
end AdS5CFT4.Protected.SPOExact
