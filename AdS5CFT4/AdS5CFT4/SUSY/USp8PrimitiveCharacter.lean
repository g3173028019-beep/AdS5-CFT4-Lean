import AdS5CFT4.SUSY.USp8TraceSplit
import AdS5CFT4.SUSY.USp8TorusCharacter
/-! The actual restricted torus action on the literal symplectic
traceless tensors. Its character is proved as a linear trace
difference, not postulated via representation dimension. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Set Set.powersetCard
theorem trace_torus(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1)(k:ℕ)(x:Grade (k+2)):
 traceMap k (torusGrade a (k+2) x)=torusGrade a k (traceMap k x):=by
 apply Subtype.ext
 exact torus_contract a hp x
def primitiveTorus(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1)(k:ℕ):Module.End ℂ (primitive k):=
 kerEnd (traceMap k) (torusGrade a (k+2)) (torusGrade a k) (trace_torus a hp k)
theorem primitive_character(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1)(k:ℕ)
 (surj:Function.Surjective (traceMap k)):
 LinearMap.trace ℂ (primitive k) (primitiveTorus a hp k)=
 (∑s:powersetCard I8 (k+2),gWeight a s)-(∑s:powersetCard I8 k,gWeight a s):=by
 obtain ⟨s,hs⟩:∃s:Grade k→ₗ[ℂ] Grade (k+2),(traceMap k).comp s=LinearMap.id:=
  (traceMap k).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
 have H:∀w,traceMap k (s w)=w:=by intro w;exact LinearMap.congr_fun hs w
 rw [←graded_character,←graded_character]
 exact split_character (traceMap k) s H _ _ (trace_torus a hp k)
theorem trace_surj_small(k:ℕ)(hk:k≤2):Function.Surjective (traceMap k):=by
 have E:k=0∨k=1∨k=2:=by omega
 rcases E with rfl|rfl|rfl
 · exact trace_zero_surj
 · exact trace_one_surj
 · exact trace_two_surj
theorem maximal_characters(a:I8→ℂ)(hp:∀i:Fin 4,a (p i)*a (m i)=1)(k:ℕ)(hk:k≤2):
 LinearMap.trace ℂ (primitive k) (primitiveTorus a hp k)=
 (∑s:powersetCard I8 (k+2),gWeight a s)-(∑s:powersetCard I8 k,gWeight a s):=
 primitive_character a hp k (trace_surj_small k hk)
#print axioms primitive_character
#print axioms maximal_characters
end AdS5CFT4.SUSY.USp8
