import AdS5CFT4.Perturbative.SU2TraceKernel
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Complete physical trace-monomial grading, not a selected charge sample

A,B,C carry actual (2,0),(1,1),(0,2) flavor charges. Every weighted homogeneous
trace-coordinate polynomial is exhausted by the previously solved finite
monomial family. Odd total degree has no such trace element. Thus on this
rank-two holomorphic trace algebra the one-loop harmonic multiplicity is
one per even total bidegree, zero otherwise. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Trace
open Finset MvPolynomial
open scoped BigOperators
set_option linter.unusedSimpArgs false

def wABC : Fin 3→ℕ×ℕ := ![(2,0),(1,1),(0,2)]
theorem w_formula (d:Fin 3→₀ℕ) :
    Finsupp.weight wABC d=(2*d 0+d 1,d 1+2*d 2) := by
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_three]
  apply Prod.ext <;> simp [wABC,Prod.smul_mk,nsmul_eq_mul] <;> omega

theorem le_mono_index (p q r:ℕ) (hr:r≤1) (d:Fin 3→₀ℕ)
    (h:Finsupp.weight wABC d=(2*p+r,2*q+r)) :
    ∃ t≤min p q,d 0=p-t∧d 1=r+2*t∧d 2=q-t := by
  rw [w_formula] at h
  have e:=congrArg Prod.fst h
  have f:=congrArg Prod.snd h
  dsimp only at e f
  let t:ℕ:=(d 1-r)/2
  have H : t≤p ∧ t≤q ∧ d 0=p-t ∧ d 1=r+2*t ∧ d 2=q-t := by
    dsimp [t]
    omega
  exact ⟨t,le_min H.1 H.2.1,H.2.2⟩

theorem monomial_expr (d:Fin 3→₀ℕ) (z:ℂ) :
    monomial d z=MvPolynomial.C z*fmono (d 0) (d 1) (d 2) := by
  have e:d=Finsupp.single 0 (d 0)+Finsupp.single 1 (d 1)+Finsupp.single 2 (d 2):=by
    ext i;fin_cases i <;> simp
  conv_lhs => rw [e,monomial_add_single,monomial_add_single,←C_mul_X_pow_eq_monomial]
  unfold fmono SU2Trace.A SU2Trace.B SU2Trace.C
  ring

theorem full_grade (p q r:ℕ) (hr:r≤1) (f:P3)
    (h:f.IsWeightedHomogeneous wABC (2*p+r,2*q+r)) :
    ∃ v:coeff,f=formalState p q r v := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero=>exact ⟨fun _=>0,by simp [formalState]⟩
  | add f g hf hg ihf ihg=>
    obtain ⟨v,hv⟩:=ihf
    obtain ⟨z,hz⟩:=ihg
    refine ⟨fun t=>v t+z t,?_⟩
    rw [hv,hz]
    simp only [formalState,map_add,add_mul,Finset.sum_add_distrib]
  | monomial d z hd=>
    obtain ⟨t,ht,P,Q,R⟩:=le_mono_index p q r hr d hd
    refine ⟨fun k=>if k=t then z else 0,?_⟩
    rw [monomial_expr,P,Q,R]
    unfold formalState
    rw [Finset.sum_eq_single t]
    · simp
    · intro j hj N
      simp [N]
    · simp [Finset.mem_range.mpr (by omega : t<min p q+1)]

theorem odd_degree_empty (m n:ℕ) (h:(m+n)%2=1) (f:P3)
    (H:f.IsWeightedHomogeneous wABC (m,n)) : f=0 := by
  apply H.eq_zero_of_no_monomials
  intro d E
  rw [w_formula] at E
  have a:=congrArg Prod.fst E
  have b:=congrArg Prod.snd E
  dsimp only at a b
  omega

/-- The state family coefficient kernel is exactly a single physical line,
for arbitrary charges p,q and either parity r. -/
theorem protected_line (p q r:ℕ) (hr:r≤1) (v:coeff)
    (H:∀ X Z:M,X.trace=0 → Z.trace=0 → readAt X Z (oneLoop (state p q r v))=0) :
    ∀ X Z:M,readAt X Z (state p q r v)=v 0*readAt X Z (state p q r (harmonic p q r)) := by
  have h:=harmonic_unique p q r v ((vanishing_iff p q r hr v).1 H)
  intro X Z
  rw [state_eval,state_eval,formalState,formalState,map_sum,map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have v0:=h t (by have T:=Finset.mem_range.mp ht;omega)
  rw [v0]
  simp [evalRing]
  ring

end AdS5CFT4.Perturbative.SU2Trace
#print axioms AdS5CFT4.Perturbative.SU2Trace.full_grade
#print axioms AdS5CFT4.Perturbative.SU2Trace.odd_degree_empty
#print axioms AdS5CFT4.Perturbative.SU2Trace.protected_line
