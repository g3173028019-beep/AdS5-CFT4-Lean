import AdS5CFT4.SUSY.CompactMixedParityDynamics
import Mathlib.LinearAlgebra.Trace
/-! Exact graded trace cancellation on each actual finite physical
length layer. This uses trace cyclicity, the original anticommutator,
and parity, not a guessed free-particle index. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

theorem finite_supertrace_cancels{V:Type*}[AddCommGroup V][Module ℂ V]
    (P S T A:Module.End ℂ V)(l:ℂ)(hl:l≠0)
    (hST:S*T+T*S=l • 1)(hp:T*P+P*T=0)(ha:T*A=A*T):
    LinearMap.trace ℂ V (P*A)=0:=by
  have htp:T*P= -(P*T):=eq_neg_of_add_eq_zero_left hp
  let tr:=LinearMap.trace ℂ V
  have J:tr (P*A*(S*T))= -tr (P*A*(T*S)):=by
    calc
      _=tr (T*(P*A*S)):=by rw [←mul_assoc,LinearMap.trace_mul_comm]
      _=tr ((T*P)*A*S):=by congr 1
      _=tr (-(P*T)*A*S):=by rw [htp]
      _=tr (-(P*(T*A)*S)):=by congr 1
      _=tr (-(P*A*(T*S))):=by rw [ha];congr 1
      _=_:=map_neg tr _
  have E:tr (P*A*(S*T+T*S))=0:=by rw [mul_add,map_add,J,neg_add_cancel]
  rw [hST,mul_smul_comm,mul_one,map_smul,smul_eq_mul] at E
  exact (mul_eq_zero.mp E).resolve_left hl

lemma actual_S_physical_cut{N l:ℕ}{v:Mix N}(h:v∈physicalCut N l):S N v∈physicalCut N l:=by
  obtain ⟨hl,hb,hf,hg⟩:=physicalCut_mem.mp h
  obtain ⟨g,b,f⟩:=S_preserves hg hb hf
  refine physicalCut_mem.mpr ⟨?_,b,f,g⟩
  have E:=LinearMap.congr_fun (flavorLength_S N) v
  change flavorLength N (S N v)=S N (flavorLength N v) at E
  rwa [hl,map_smul] at E
lemma actual_T_physical_cut{N l:ℕ}{v:Mix N}(h:v∈physicalCut N l):flavorT N v∈physicalCut N l:=by
  obtain ⟨hl,hb,hf,hg⟩:=physicalCut_mem.mp h
  obtain ⟨g,b,f⟩:=actual_flavor_T_physical hg hb hf
  refine physicalCut_mem.mpr ⟨?_,b,f,g⟩
  have E:=LinearMap.congr_fun (flavorLength_T N) v
  change flavorLength N (flavorT N v)=flavorT N (flavorLength N v) at E
  rwa [hl,map_smul] at E

def physicalS(N l:ℕ):Module.End ℂ (physicalCut N l):=(S N).restrict fun _ h=>actual_S_physical_cut h
def physicalT(N l:ℕ):Module.End ℂ (physicalCut N l):=(flavorT N).restrict fun _ h=>actual_T_physical_cut h
def physicalParity(N l:ℕ):Module.End ℂ (physicalCut N l):=(mixedParity N).restrict fun _ h=>actual_parity_physical h
lemma physical_ST(N l:ℕ):
    physicalS N l*physicalT N l+physicalT N l*physicalS N l=(l:ℂ) • 1:=by
  apply LinearMap.ext;intro v
  apply Subtype.ext
  change S N (flavorT N (v:Mix N))+flavorT N (S N (v:Mix N))=(l:ℂ) • (v:Mix N)
  exact (actual_flavor_anti_read (v:Mix N)).trans (physicalCut_mem.mp v.property).1
lemma physical_T_parity(N l:ℕ):physicalT N l*physicalParity N l+physicalParity N l*physicalT N l=0:=by
  apply LinearMap.ext;intro v
  apply Subtype.ext
  change flavorT N (mixedParity N (v:Mix N))+mixedParity N (flavorT N (v:Mix N))=0
  rw [add_comm]
  exact LinearMap.congr_fun (actual_parity_T N) (v:Mix N)
lemma physical_T_H(N l:ℕ):Commute (physicalT N l) (physicalH N l):=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change flavorT N (H N (v:Mix N))=H N (flavorT N (v:Mix N))
  exact LinearMap.congr_fun (actual_flavor_T_H N) (v:Mix N)

#print axioms finite_supertrace_cancels
#print axioms physical_ST
#print axioms physical_T_parity
#print axioms physical_T_H
end AdS5CFT4.SUSY.CompactMixed
