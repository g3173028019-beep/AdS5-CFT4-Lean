import AdS5CFT4.Perturbative.SU2TraceCommuting

/-! # Exact one-loop protected coefficients at every rank-two pair charge

For charges (2p+r,2q+r), r=0 or 1, use the full invariant monomials
A^(p−t)B^(r+2t)C^(q−t), 0≤t≤min(p,q). D₂ sends their sum to the
discriminant times a shorter polynomial; coefficient separation over actual
traceless matrices gives the exact adjacent recurrence. No asymptotic N
approximation or assertion of a nonperturbative protected chiral ring.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Trace
open Finset Polynomial BMN
open scoped BigOperators
set_option linter.unusedSimpArgs false
abbrev coeff := ℕ→ℂ

def state (p q r:ℕ) (v:coeff) : P2 :=
  ∑ t∈range (min p q+1), MvPolynomial.C (v t)*mono (p-t) (r+2*t) (q-t)
def formalState (p q r:ℕ) (v:coeff) : P3 :=
  ∑ t∈range (min p q+1), MvPolynomial.C (v t)*fmono (p-t) (r+2*t) (q-t)

def step (p q r:ℕ) (v:coeff) (t:ℕ) : ℂ :=
  8*(p-t:ℕ)*(q-t:ℕ)*v t-4*((r+2*(t+1)).choose 2:ℕ)*v (t+1)

def lower (p q r:ℕ) (v:coeff) : P2 :=
  ∑ t∈range (min p q),MvPolynomial.C (step p q r v t)*mono (p-t-1) (r+2*t) (q-t-1)
def formalLower (p q r:ℕ) (v:coeff) : P3 :=
  ∑ t∈range (min p q),MvPolynomial.C (step p q r v t)*fmono (p-t-1) (r+2*t) (q-t-1)

theorem state_eval (p q r:ℕ) (v:coeff) (X Z:M) :
    readAt X Z (state p q r v)=evalRing X Z (formalState p q r v) := by
  have C₁ (z:ℂ):readAt X Z (MvPolynomial.C z)=z:=by simp [readAt]
  have C₂ (z:ℂ):evalRing X Z (MvPolynomial.C z)=z:=by simp [evalRing]
  simp only [state,formalState,map_sum,map_mul,C₁,C₂,eval_mono]

theorem lower_eval (p q r:ℕ) (v:coeff) (X Z:M) :
    readAt X Z (lower p q r v)=evalRing X Z (formalLower p q r v) := by
  have C₁ (z:ℂ):readAt X Z (MvPolynomial.C z)=z:=by simp [readAt]
  have C₂ (z:ℂ):evalRing X Z (MvPolynomial.C z)=z:=by simp [evalRing]
  simp only [lower,formalLower,map_sum,map_mul,C₁,C₂,eval_mono]

theorem actual_lower (p q r:ℕ) (hr:r≤1) (v:coeff) :
    oneLoop (state p q r v)=K*lower p q r v := by
  let m:=min p q
  unfold state lower
  rw [loop_sum]
  simp only [loop_scale,full_monomial]
  let f:=fun t:ℕ=>MvPolynomial.C (v t)*(8:P2)*(↑(p-t):P2)*(↑(q-t):P2)*mono (p-t-1) (r+2*t) (q-t-1)
  let g:=fun t:ℕ=>MvPolynomial.C (v t)*(4:P2)*(↑((r+2*t).choose 2):P2)*mono (p-t) (r+2*t-2) (q-t)
  have E (t:ℕ):
      MvPolynomial.C (v t)*(K*((8:P2)*(↑(p-t):P2)*(↑(q-t):P2)*mono (p-t-1) (r+2*t) (q-t-1)-
          (4:P2)*(↑((r+2*t).choose 2):P2)*mono (p-t) (r+2*t-2) (q-t)))=K*(f t-g t):=by
    dsimp [f,g];push_cast;ring
  simp_rw [E,←Finset.mul_sum,Finset.sum_sub_distrib]
  have f0:f m=0:=by
    dsimp [f,m]
    rcases le_total p q with H|H
    · simp [min_eq_left H]
    · simp [min_eq_right H]
  have g0:g 0=0:=by
    have hr':r.choose 2=0:=Nat.choose_eq_zero_of_lt (by omega)
    simp [g,hr']
  change K*((∑ t∈range (m+1),f t)-(∑ t∈range (m+1),g t))=_
  rw [Finset.sum_range_succ,Finset.sum_range_succ',f0,g0]
  simp only [add_zero]
  rw [←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have t0:t<m:=Finset.mem_range.mp ht
  have P:p-(t+1)=p-t-1:=by omega
  have Q:q-(t+1)=q-t-1:=by omega
  have R:r+2*(t+1)-2=r+2*t:=by omega
  simp only [f,g,P,Q,R,step,map_sub,map_mul,map_ofNat,map_natCast]
  -- C coefficient linearity and equality of the two genuinely aligned words.
  simp only [map_natCast, mul_assoc]
  push_cast
  ring

/-- Separate coefficients by the B exponent, after setting A=C=1.
This is an actual coefficient theorem, not evaluation on finitely many
samples of a long polynomial. -/
theorem coefficient_separation (p q r m:ℕ) (v:coeff)
    (h:∑ t∈range m,MvPolynomial.C (v t)*fmono (p-t) (r+2*t) (q-t)=0)
    (t:ℕ) (ht:t<m) : v t=0 := by
  have H:=congrArg specialize h
  simp only [map_sum,map_mul,map_zero,specialize_mono] at H
  have E (z:ℂ) : specialize (MvPolynomial.C z)=Polynomial.C z:=by simp [specialize]
  simp only [E] at H
  have J:=congrArg (fun f:Polynomial ℂ=>f.coeff (r+2*t)) H
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero] at J
  rw [Finset.sum_eq_single t] at J
  · simpa using J
  · intro u hu un
    have N:r+2*u≠r+2*t:=by omega
    simp [N,Ne.symm N,Ne.symm un]
  · simp [Finset.mem_range.mpr ht]

theorem vanishing_iff (p q r:ℕ) (hr:r≤1) (v:coeff) :
    (∀ X Z:M,X.trace=0 → Z.trace=0 → readAt X Z (oneLoop (state p q r v))=0) ↔
      (∀ t<min p q,step p q r v t=0) := by
  constructor
  · intro h
    have E: discr*formalLower p q r v=0:=no_trace_relation _ (by
      intro X Z hX hZ
      have H:=h X Z hX hZ
      rw [actual_lower p q r hr,map_mul,K_at X Z hX hZ,lower_eval] at H
      simpa [discr] using H)
    have Z:formalLower p q r v=0:=(mul_eq_zero.mp E).resolve_left discr_nonzero
    intro t ht
    exact coefficient_separation (p-1) (q-1) r (min p q) (step p q r v)
      (by simpa [formalLower,show ∀ t:ℕ,p-1-t=p-t-1 by intro;omega,
        show ∀ t:ℕ,q-1-t=q-t-1 by intro;omega] using Z) t ht
  · intro h X Z hX hZ
    have Z:lower p q r v=0:=by
      unfold lower
      apply Finset.sum_eq_zero;intro t ht
      simp [h t (Finset.mem_range.mp ht)]
    rw [actual_lower p q r hr,Z,mul_zero,map_zero]

/-- Normalized unique coefficient family. Bidegree parity r is 0 or 1. -/
def harmonic (p q r:ℕ) : coeff
  | 0=>1
  | t+1=> (2*(p-t:ℕ)*(q-t:ℕ):ℂ)/((r+2*(t+1)).choose 2:ℕ)*harmonic p q r t

theorem denom_nonzero (r t:ℕ) : ((r+2*(t+1)).choose 2:ℂ)≠0 := by
  have H:0<(r+2*(t+1)).choose 2:=Nat.choose_pos (by omega)
  exact_mod_cast H.ne'

theorem harmonic_step (p q r t:ℕ) : step p q r (harmonic p q r) t=0 := by
  unfold step
  rw [harmonic]
  field_simp [denom_nonzero r t]
  ring

theorem harmonic_unique (p q r:ℕ) (v:coeff) (H:∀ t<min p q,step p q r v t=0) :
    ∀ t≤min p q,v t=v 0*harmonic p q r t := by
  intro t
  induction t with
  | zero=>intro _;simp [harmonic]
  | succ t ih=>
    intro ht
    have h:=H t (by omega)
    unfold step at h
    rw [ih (by omega)] at h
    rw [harmonic]
    field_simp [denom_nonzero r t]
    linear_combination -h/4

theorem harmonic_nonzero (p q r:ℕ) :
    ∃ X Z:M,X.trace=0∧Z.trace=0∧readAt X Z (state p q r (harmonic p q r))≠0 := by
  by_contra H
  push_neg at H
  have Z:formalState p q r (harmonic p q r)=0:=no_trace_relation _ (by
    intro X Z hX hZ;rw [←state_eval];exact H X Z hX hZ)
  have E:=coefficient_separation p q r (min p q+1) (harmonic p q r) Z 0 (by omega)
  norm_num [harmonic] at E

theorem harmonic_actual (p q r:ℕ) (hr:r≤1) :
    (∀ X Z:M,X.trace=0 → Z.trace=0 →
        readAt X Z (oneLoop (state p q r (harmonic p q r)))=0) ∧
    (∃ X Z:M,X.trace=0∧Z.trace=0∧readAt X Z (state p q r (harmonic p q r))≠0) :=
  ⟨(vanishing_iff p q r hr _).2 (fun t _=>harmonic_step p q r t), harmonic_nonzero p q r⟩

end AdS5CFT4.Perturbative.SU2Trace
#print axioms AdS5CFT4.Perturbative.SU2Trace.actual_lower
#print axioms AdS5CFT4.Perturbative.SU2Trace.vanishing_iff
#print axioms AdS5CFT4.Perturbative.SU2Trace.harmonic_unique
#print axioms AdS5CFT4.Perturbative.SU2Trace.harmonic_actual
