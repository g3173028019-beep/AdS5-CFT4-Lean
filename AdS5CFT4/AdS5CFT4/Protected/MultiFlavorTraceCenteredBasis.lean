import AdS5CFT4.Protected.MultiFlavorTraceCenter
/-! Stable, genuinely independent traceless mixed-necklace packet.
Every singleton-free graph has an all-off-diagonal distinct-color
marker; thus center subtraction cannot identify different such graphs.
Measured positivity is on the centered polynomials, not U(N)'s raw Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def centeredTrace(f:Fin n→F)(s:TraceType n):P F N:=centerMap N (trace f s)

def tracelessEntries(x:Label F N→ℂ)(e:Label F N):ℂ:=
 x e-if e.2.1=e.2.2 then (N:ℂ)⁻¹*∑i:Fin N,x (e.1,(i,i)) else 0

theorem zero_trace(h:N≠0)(x:Label F N→ℂ)(a:F):
 ∑i:Fin N,tracelessEntries x (a,(i,i))=0:=by
 have H:(N:ℂ)≠0:=by exact_mod_cast h
 simp only [tracelessEntries,ite_true,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 field_simp [H] <;>ring

theorem actual_centered_eval(x:Label F N→ℂ)(f:Fin n→F)(s:TraceType n):
 eval x (centeredTrace f s)=∑u:Coloring N n,∏i:Fin n,tracelessEntries x (edge f s u i):=by
 unfold centeredTrace trace word
 simp only [map_sum,map_prod,centerMap,aeval_X]
 apply sum_congr rfl
 intro u _
 apply prod_congr rfl
 intro i _
 by_cases H:(edge f s u i).2.1=(edge f s u i).2.2
 · simp [tracelessEntries,H]
 · simp [tracelessEntries,H]

theorem centered_independent{A:Type*}[Fintype A](h:n≤N)(f:Fin n→F)(s:A→TraceType n)
 (D:∀i:A,∀j,s i j≠j)(distinct:∀i j:A,i≠j→¬sameOrbit f (s i) (s j))(c:A→ℂ)
 (zero:(∑i:A,C (c i)*centeredTrace (N:=N) f (s i))=0):∀i:A,c i=0:=by
 intro i
 have H:=congrArg (fun p:P F N=>(offDiag N p).coeff (marker h f (s i))) zero
 have K (a:ℂ):offDiag (F:=F) N (C a)=C a:=by simp [offDiag]
 simp only [map_sum,map_mul,K,map_zero,coeff_sum,coeff_C_mul,
   MvPolynomial.coeff_zero,Finsupp.zero_apply,centeredTrace,marker_centered h f (s i) _ (D i)] at H
 rw [sum_eq_single i] at H
 · have C0:(trace (N:=N) f (s i)).coeff (marker h f (s i))≠0:=by
     intro E
     simpa [E] using own_marker_positive h f (s i)
   exact (mul_eq_zero.mp H).resolve_right C0
 · intro j _ H0
   rw [marker_disjoint h f (s i) (s j) (distinct i j (Ne.symm H0)),mul_zero]
 · simp

theorem centered_linear_independent{A:Type*}[Fintype A](h:n≤N)(f:Fin n→F)(s:A→TraceType n)
 (D:∀i:A,∀j,s i j≠j)(distinct:∀i j:A,i≠j→¬sameOrbit f (s i) (s j)):
 LinearIndependent ℂ (fun i=>centeredTrace (N:=N) f (s i)):=by
 apply Fintype.linearIndependent_iff.mpr
 intro c H
 exact centered_independent h f s D distinct c (by simpa [smul_eq_C_mul] using H)

theorem centered_gram_positive{A:Type*}[Fintype A](h:n≤N)(f:Fin n→F)(s:A→TraceType n)
 (D:∀i:A,∀j,s i j≠j)(distinct:∀i j:A,i≠j→¬sameOrbit f (s i) (s j))(c:A→ℂ)
 (H:∃i,c i≠0):
 0<(Gaussian.inner (∑i:A,C (c i)*centeredTrace (N:=N) f (s i))
   (∑i:A,C (c i)*centeredTrace (N:=N) f (s i))).re:=by
 obtain ⟨i,Hi⟩:=H
 apply Gaussian.self_pos
 intro Z
 exact Hi (centered_independent h f s D distinct c Z i)

#print axioms actual_centered_eval
#print axioms zero_trace
#print axioms centered_linear_independent
#print axioms centered_gram_positive
end AdS5CFT4.Protected.MultiFlavorTrace
