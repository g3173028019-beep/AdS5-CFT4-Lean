import AdS5CFT4.Protected.MultiFlavorRepeatedOrbitGram
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
variable {F:Type*}[Fintype F] {n:ℕ}
def orbitAverage(f:Fin n→F)(v:P n→ℂ)(s:P n):ℂ:=(Fintype.card (Stab f):ℂ)⁻¹*∑p:Stab f,v (orbitConj p.val s)
lemma orbit_mul(f:Fin n→F)(p q:Stab f)(s:P n):orbitConj p.val (orbitConj q.val s)=orbitConj (p*q).val s:=by
 simp only [orbitConj_read,Subgroup.coe_mul];group
theorem actual_average_invariant(f:Fin n→F)(v:P n→ℂ):orbitInvariant f (orbitAverage f v):=by
 intro q s
 unfold orbitAverage
 apply congrArg (fun z:ℂ=>(Fintype.card (Stab f):ℂ)⁻¹*z)
 conv_rhs=>rw [←Equiv.sum_comp (Equiv.mulRight q)]
 apply sum_congr rfl;intro p _
 exact congrArg v (orbit_mul f p q s)
lemma actual_packet_move(N:ℕ)(f:Fin n→F)(v:P n→ℂ)(p:Stab f):
 literalPacket N f (fun s=>v (orbitConj p.val s))=literalPacket N f v:=by
 unfold literalPacket
 conv_rhs=>rw [←Equiv.sum_comp (orbitConj p.val)]
 apply sum_congr rfl;intro s _
 rw [actual_trace_conj N f p.val p.property]
theorem actual_average_packet(N:ℕ)(f:Fin n→F)(v:P n→ℂ):literalPacket N f (orbitAverage f v)=literalPacket N f v:=by
 have nz:(Fintype.card (Stab f):ℂ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=Stab f)).ne'
 calc _=(∑s:P n,C ((Fintype.card (Stab f):ℂ)⁻¹)*(∑p:Stab f,C (v (orbitConj p.val s))*traceLiteral (N:=N) f s)):=by
         unfold literalPacket orbitAverage
         simp only [map_mul,map_sum,mul_assoc,sum_mul]
      _=C ((Fintype.card (Stab f):ℂ)⁻¹)*∑p:Stab f,literalPacket N f (fun s=>v (orbitConj p.val s)):=by
         rw [←mul_sum,sum_comm];rfl
      _=_:=by
         simp_rw [actual_packet_move N f v]
         rw [sum_const,nsmul_eq_mul,card_univ,←map_natCast (C:ℂ→+*PolyF F N),←mul_assoc,←map_mul,inv_mul_cancel₀ nz,map_one,one_mul]
theorem actual_averaged_gram(N:ℕ)(f:Fin n→F)(S:Sewasured N f)(v:P n→ℂ):
 Gaussian.inner (literalPacket N f v) (literalPacket N f v)=(Fintype.card (Stab f):ℂ)*qform N (orbitAverage f v):=by
 rw [←actual_average_packet N f v]
 exact actual_invariant_packet_gram N f S _ (actual_average_invariant f v)
#print axioms actual_average_invariant
#print axioms actual_average_packet
#print axioms actual_averaged_gram
end AdS5CFT4.Protected.MultiFlavorJM
