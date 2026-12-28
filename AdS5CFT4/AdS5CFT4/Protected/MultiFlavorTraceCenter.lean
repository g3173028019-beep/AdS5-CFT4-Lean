import AdS5CFT4.Protected.MultiFlavorTraceStableBasis
/-! Actual subtraction of each matrix's own trace, followed by
restriction to off-diagonal matrix entries. This restriction preserves
distinct-color markers of all trace networks without singleton cycles.
It does not preserve the unprojected Gaussian Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag actual_Weyl_orbit_iff)
open AdS5CFT4.Protected.FlavorWick (exponents exp_iff)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def offDiag(N:ℕ):P F N→ₐ[ℂ]P F N:=
 aeval (fun e:Label F N=>if e.2.1=e.2.2 then 0 else X e)

def centerMap(N:ℕ):P F N→ₐ[ℂ]P F N:=
 aeval (fun e:Label F N=>X e-if e.2.1=e.2.2 then
   C ((N:ℂ)⁻¹)*∑i:Fin N,X (e.1,(i,i)) else 0)

theorem off_center:(offDiag (F:=F) N).comp (centerMap N)=offDiag N:=by
 ext e
 simp only [AlgHom.comp_apply,centerMap,aeval_X,map_sub,map_mul,map_sum]
 by_cases H:e.2.1=e.2.2
 · simp [H,offDiag,aeval_X]
 · simp [H]

def cleanColor(s:TraceType n)(u:Coloring N n):Prop:=∀i,u i≠u (s i)

lemma clean_word(f:Fin n→F)(s:TraceType n)(u:Coloring N n):
 offDiag N (word f s u)=if cleanColor s u then word f s u else 0:=by
 unfold word
 rw [map_prod]
 by_cases H:cleanColor s u
 · rw [if_pos H]
   apply prod_congr rfl
   intro i _
   simp [offDiag,edge,edgeWord,H i]
 · rw [if_neg H]
   simp only [cleanColor,not_forall,not_not] at H
   obtain ⟨i,hi⟩:=H
   apply prod_eq_zero (mem_univ i)
   simp [offDiag,edge,edgeWord,hi]

lemma clean_marker(h:n≤N)(f:Fin n→F)(s t:TraceType n)
 (D:∀i,s i≠i)(v:Coloring N n)(H:exponents (edge f t v)=marker h f s):cleanColor t v:=by
 have B:bag (edge f t v)=bag (edge f s (injectiveColor h)):=(exp_iff _ _).mp H
 obtain ⟨p,hp⟩:=(actual_Weyl_orbit_iff _ _).mp B
 intro i E
 have K:edge f t v i=edge f s (injectiveColor h) (p i):=congrFun hp i
 have H1:=congrArg (fun e:Label F N=>e.2.1) K
 have H2:=congrArg (fun e:Label F N=>e.2.2) K
 change v i=injectiveColor h (p i) at H1
 change v (t i)=injectiveColor h (s (p i)) at H2
 exact D (p i) ((distinct_color h (H2.symm.trans (E.symm.trans H1))))

theorem marker_offDiag(h:n≤N)(f:Fin n→F)(s t:TraceType n)(D:∀i,s i≠i):
 ((offDiag N) (trace f t)).coeff (marker h f s)=(trace f t).coeff (marker h f s):=by
 unfold trace
 rw [map_sum, coeff_sum, coeff_sum]
 apply sum_congr rfl
 intro v _
 rw [clean_word]
 by_cases H:cleanColor t v
 · rw [if_pos H]
 · rw [if_neg H,literal_monomial,coeff_monomial]
   have E:exponents (edge f t v)≠marker h f s:=fun Q=>H (clean_marker h f s t D v Q)
   simp [E,Ne.symm E]
 
theorem marker_centered(h:n≤N)(f:Fin n→F)(s t:TraceType n)(D:∀i,s i≠i):
 (offDiag N (centerMap N (trace f t))).coeff (marker h f s)=(trace f t).coeff (marker h f s):=by
 have Q:=congrArg (fun a: P F N→ₐ[ℂ]P F N=>a (trace f t)) (off_center (F:=F) (N:=N))
 change offDiag N (centerMap N (trace f t))=offDiag N (trace f t) at Q
 rw [Q,marker_offDiag h f s t D]

#print axioms off_center
#print axioms marker_centered
end AdS5CFT4.Protected.MultiFlavorTrace
