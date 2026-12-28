import AdS5CFT4.Protected.MultiFlavorTraceOrbit
/-! At rank N at least total charge n the actual monomial with
n distinct color labels detects precisely one flavor-preserving
conjugacy class. Thus every chosen set of different mixed-necklace
orbits has genuinely independent trace polynomials at stable rank. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS5CFT4.Protected.ColorLoops
open AdS5CFT4.Protected.FlavorWick (exponents exp_iff)
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag actual_Weyl_orbit_iff)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

def injectiveColor(h:n≤N):Coloring N n:=Fin.castLE h

lemma distinct_color(h:n≤N):Function.Injective (injectiveColor h):=Fin.castLE_injective h

def marker(h:n≤N)(f:Fin n→F)(s:TraceType n):Label F N→₀ℕ:=
 exponents (edge f s (injectiveColor h))

theorem marker_matches(h:n≤N)(f:Fin n→F)(s t:TraceType n)(v:Coloring N n)
 (H:exponents (edge f t v)=marker h f s):sameOrbit f s t:=by
 have B:bag (edge f t v)=bag (edge f s (injectiveColor h)):=(exp_iff _ _).mp H
 obtain ⟨p,hp⟩:=(actual_Weyl_orbit_iff _ _).mp B
 have hp':edge f t v∘p.symm=edge f s (injectiveColor h):=by
   rw [hp]
   funext i
   simp
 have M:=(actual_matching f s t p.symm (injectiveColor h) v).mp hp'
 have C:=(matching_iff s t p.symm (injectiveColor h) v).mp M.2
 refine ⟨p.symm,M.1,?_⟩
 apply Equiv.ext
 intro i
 exact distinct_color h (C.2 i)

theorem marker_disjoint(h:n≤N)(f:Fin n→F)(s t:TraceType n)(H:¬sameOrbit f s t):
 (trace (N:=N) f t).coeff (marker h f s)=0:=by
 rw [actual_coeff]
 apply sum_eq_zero
 intro v _
 exact if_neg (fun E=>H (marker_matches h f s t v E))

theorem own_marker_positive(h:n≤N)(f:Fin n→F)(s:TraceType n):
 0<((trace (N:=N) f s).coeff (marker h f s)).re:=by
 rw [actual_coeff,Complex.re_sum]
 apply Finset.sum_pos' (fun u _=>by split_ifs <;>norm_num)
 refine ⟨injectiveColor h,mem_univ _,?_⟩
 simp [marker]

theorem stable_independent{A:Type*}[Fintype A](h:n≤N)(f:Fin n→F)(s:A→TraceType n)
 (distinct:∀i j:A,i≠j→¬sameOrbit f (s i) (s j))(c:A→ℂ)
 (zero:(∑i:A,C (c i)*trace (N:=N) f (s i))=0):
 ∀i:A,c i=0:=by
 intro i
 have H:=congrArg (fun p:P F N=>p.coeff (marker h f (s i))) zero
 simp only [coeff_sum,coeff_C_mul,MvPolynomial.coeff_zero,Finsupp.zero_apply] at H
 rw [sum_eq_single i] at H
 · have C0:(trace (N:=N) f (s i)).coeff (marker h f (s i))≠0:=by
    intro E
    have H0:=own_marker_positive h f (s i)
    simpa [E] using H0
   exact (mul_eq_zero.mp H).resolve_right C0
 · intro j _ H0
   rw [marker_disjoint h f (s i) (s j) (distinct i j (Ne.symm H0)),mul_zero]
 · simp

theorem genuine_linear_independence{A:Type*}[Fintype A](h:n≤N)(f:Fin n→F)(s:A→TraceType n)
 (distinct:∀i j:A,i≠j→¬sameOrbit f (s i) (s j)):
 LinearIndependent ℂ (fun i=>trace (N:=N) f (s i)):=by
 apply Fintype.linearIndependent_iff.mpr
 intro c H
 exact stable_independent h f s distinct c (by simpa [smul_eq_C_mul] using H)

theorem stable_gram_positive{A:Type*}[Fintype A](h:n≤N)(f:Fin n→F)(s:A→TraceType n)
 (distinct:∀i j:A,i≠j→¬sameOrbit f (s i) (s j))(c:A→ℂ)(H:∃i,c i≠0):
 0<(Gaussian.inner (∑i:A,C (c i)*trace (N:=N) f (s i))
                  (∑i:A,C (c i)*trace (N:=N) f (s i))).re:=by
 obtain ⟨i,Hi⟩:=H
 apply Gaussian.self_pos
 intro Z
 exact Hi (stable_independent h f s distinct c Z i)

#print axioms genuine_linear_independence
#print axioms stable_gram_positive
#print axioms marker_matches
#print axioms own_marker_positive
#print axioms stable_independent
end AdS5CFT4.Protected.MultiFlavorTrace
