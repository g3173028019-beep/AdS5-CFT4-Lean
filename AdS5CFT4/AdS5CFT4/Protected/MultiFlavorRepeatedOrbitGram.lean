import AdS5CFT4.Protected.MultiFlavorRepeatedMarked
import AdS5CFT4.Protected.MultiFlavorTraceJMPhysicalNull
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate BigOperators
variable {F:Type*}[Fintype F] {N n:ℕ}
def flavorStab(f:Fin n→F):Subgroup (P n) where
 carrier:={p | f∘p=f}
 one_mem':=by simp [Function.comp_def]
 mul_mem':=by
   intro p q hp hq;funext i
   change f (p (q i))=f i
   exact (congrFun hp (q i)).trans (congrFun hq i)
 inv_mem':=by
   intro p hp;funext i
   have E:=congrFun hp (p⁻¹ i)
   simpa [Function.comp_def] using E.symm
abbrev Stab(f:Fin n→F):= ↥(flavorStab f)
def orbitConj(p:P n):P n≃P n:=(Equiv.mulLeft p).trans (Equiv.mulRight p⁻¹)
lemma orbitConj_read(p s:P n):orbitConj p s=p*s*p⁻¹:=rfl
def colorMove(N:ℕ)(p:P n):Coloring N n≃Coloring N n where
 toFun u:=u∘⇑(p⁻¹:P n)
 invFun v:=v∘p
 left_inv u:=by funext i;simp [Function.comp_def]
 right_inv v:=by funext i;simp [Function.comp_def]
lemma move_word(f:Fin n→F)(p:P n)(hp:f∘p=f)(s:P n)(u:Coloring N n):
 wordLiteral f (orbitConj p s) (colorMove N p u) univ=wordLiteral f s u univ:=by
 have M:entry f (orbitConj p s) (colorMove N p u)∘p=entry f s u:=by
   apply (matching_general f s (orbitConj p s) p u (colorMove N p u)).mpr
   refine ⟨hp,rfl,?_⟩
   have E:p⁻¹*(orbitConj p s)*p*s⁻¹=1:=by rw [orbitConj_read];group
   rw [E];intro i;rfl
 unfold wordLiteral
 conv_lhs=>rw [←Equiv.prod_comp p]
 apply prod_congr rfl;intro i _
 exact congrArg X (congrFun M i)
theorem actual_trace_conj(N:ℕ)(f:Fin n→F)(p:P n)(hp:f∘p=f)(s:P n):traceLiteral (N:=N) f (orbitConj p s)=traceLiteral f s:=by
 unfold traceLiteral
 conv_lhs=>rw [←Equiv.sum_comp (colorMove N p)]
 apply sum_congr rfl;intro u _;exact move_word f p hp s u
def orbitInvariant(f:Fin n→F)(v:P n→ℂ):Prop:=∀p:Stab f,∀s:P n,v (orbitConj p.val s)=v s
lemma repeated_stab_gram(N:ℕ)(f:Fin n→F)(S:Sewasured N f)(s t:P n):
 Gaussian.inner (traceLiteral (N:=N) f s) (traceLiteral f t)=∑p:Stab f,W N (p.val⁻¹*t*p.val*s⁻¹):=by
 rw [actual_repeated_literal_gram N f S,←sum_filter,←sum_subtype_eq_sum_filter,Finset.subtype_univ]
 let e : {p:P n // f∘p=f} ≃ Stab f := ⟨fun p=>⟨p.val,p.property⟩,fun p=>⟨p.val,p.property⟩,fun p=>Subtype.ext rfl,fun p=>Subtype.ext rfl⟩
 exact Fintype.sum_equiv e _ _ (fun p=>rfl)
lemma actual_stab_row(N:ℕ)(f:Fin n→F)(S:Sewasured N f)(v:P n→ℂ)(I:orbitInvariant f v)(s:P n):
 Gaussian.inner (traceLiteral (N:=N) f s) (literalPacket N f v)=(Fintype.card (Stab f):ℂ)*G N v s:=by
 unfold literalPacket
 simp_rw [inner_sum_right,inner_scalarR,repeated_stab_gram N f S,mul_sum]
 rw [sum_comm]
 have E(p:Stab f):(∑t:P n,v t*W N (p.val⁻¹*t*p.val*s⁻¹))=G N v s:=by
   let e:P n≃P n:=(Equiv.mulRight s).trans (orbitConj p.val)
   rw [←Equiv.sum_comp e]
   unfold G
   apply sum_congr rfl;intro q _
   have T:e q=orbitConj p.val (q*s):=rfl
   rw [T,I p (q*s),orbitConj_read,show p.val⁻¹*(p.val*(q*s)*p.val⁻¹)*p.val*s⁻¹=q by group]
   ring
 simp_rw [E]
 simp [sum_const,nsmul_eq_mul]
def qform(N:ℕ)(v:P n→ℂ):ℂ:=∑s:P n,conj (v s)*G N v s
theorem actual_invariant_packet_gram(N:ℕ)(f:Fin n→F)(S:Sewasured N f)(v:P n→ℂ)(I:orbitInvariant f v):
 Gaussian.inner (literalPacket N f v) (literalPacket N f v)=(Fintype.card (Stab f):ℂ)*qform N v:=by
 conv_lhs=>arg 1;rw [literalPacket]
 simp_rw [inner_sum_left,inner_scalarL,actual_stab_row N f S v I]
 unfold qform;rw [mul_sum]
 apply sum_congr rfl;intro s _;ring
#print axioms actual_trace_conj
#print axioms actual_stab_row
#print axioms actual_invariant_packet_gram
end AdS5CFT4.Protected.MultiFlavorJM
