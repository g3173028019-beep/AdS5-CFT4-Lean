import AdS5CFT4.Protected.HolomorphicTraceQuotient
noncomputable section
namespace AdS5CFT4.Protected.HoloTrace
open Finset Matrix MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly Coord H letter)
open scoped Classical BigOperators
variable {F:Type*} [Fintype F] [LinearOrder F] {N:ℕ}
abbrev P (F:Type*) (N:ℕ):=Poly F (Fin N)
lemma single_obs(f:F): (obs [f]:P F N)=∑i:Fin N,X (f,i,i):=by simp [obs,word,letter,Matrix.trace]
def center(N:ℕ):P F N→ₐ[ℂ]P F N:=aeval (fun e:Coord F (Fin N)=>X e-if e.2.1=e.2.2 then C ((N:ℂ)⁻¹)*obs [e.1] else 0)
lemma center_trace(hN:N≠0)(f:F): center N (obs [f]:P F N)=0:=by
 rw [single_obs,map_sum]
 simp only [center,aeval_X,if_pos rfl,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 rw [←single_obs]
 have K:((N:ℕ):P F N)*C ((N:ℂ)⁻¹)=1:=by
  rw [←map_natCast (C:ℂ→+*P F N),←map_mul,mul_inv_cancel₀ (by exact_mod_cast hN),map_one]
 rw [if_true,←mul_assoc,K,one_mul,sub_self]
lemma singleton_mk(f:F):Ideal.Quotient.mk (traceIdeal:Ideal (P F N)) (obs [f])=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (trace_mem f)
lemma mk_center_hom: (Ideal.Quotient.mkₐ ℂ (traceIdeal:Ideal (P F N))).comp (center N)=Ideal.Quotient.mkₐ ℂ traceIdeal:=by
 apply MvPolynomial.algHom_ext
 intro e
 simp only [AlgHom.comp_apply,center,aeval_X,Ideal.Quotient.mkₐ_eq_mk,map_sub]
 by_cases D:e.2.1=e.2.2 <;> simp [D,singleton_mk]
lemma mk_center(P₀:P F N):Ideal.Quotient.mk traceIdeal (center N P₀)=Ideal.Quotient.mk traceIdeal P₀:=congrArg (fun f:P F N→ₐ[ℂ] (P F N ⧸ traceIdeal)=>f P₀) mk_center_hom
lemma center_kills(hN:N≠0): (traceIdeal:Ideal (P F N))≤RingHom.ker (center (F:=F) N).toRingHom:=by
 apply Ideal.span_le.mpr
 rintro _ ⟨f,rfl⟩
 exact center_trace hN f
lemma actual_center_eq(hN:N≠0)(A B:P F N):center N A=center N B ↔ Ideal.Quotient.mk traceIdeal A=Ideal.Quotient.mk traceIdeal B:=by
 constructor
 · intro h;rw [←mk_center A,←mk_center B,h]
 · intro h
   have K:=center_kills hN (Ideal.Quotient.eq.mp h)
   change center N (A-B)=0 at K
   rwa [map_sub,sub_eq_zero] at K
/-- The original H restricted to the real trace-free coordinate slice, not an invented matrix action. -/
theorem actual_center_H(hN:N≠0)(A:P F N):center N (H (center N A))=center N (H A):=(actual_center_eq hN _ _).2 (quotient_congr _ _ (mk_center A))
#print axioms actual_center_eq
#print axioms actual_center_H
end AdS5CFT4.Protected.HoloTrace
