import AdS5CFT4.Moduli.D3RRHodge
/-! The real Euclidean IIB dual nine-form, not the Lorentzian self-dual
five-form. Use the existing actual increasing-subset wedge basis but
replace its pseudo-orthonormal raising signs by Euclidean positive
ones. A 9-form has exactly one omitted index; Hodge signs are those
of the oriented ten-frame, with star²=−1 on one- and nine-forms. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton
open Finset RR
open scoped BigOperators
abbrev J:=Fin 10
abbrev One:=J→ℝ
abbrev Nine:=RR.Form 9

def missing9 (i:J):RR.Sub 9:=⟨Finset.univ.erase i,by rw [card_erase_of_mem (mem_univ i)];decide⟩
theorem omit_unique {i j:J}(h:missing9 i=missing9 j):i=j:=by
  by_contra hn
  have a:i∈(missing9 j).1:=by simp [missing9,hn]
  have b:i∉(missing9 i).1:=by simp [missing9]
  exact b (h.symm ▸ a)
theorem omit_surj(S:RR.Sub 9):∃ i:J,missing9 i=S:=by
  have h:S.1ᶜ.card=1:=by rw [card_compl,S.2];decide
  obtain ⟨i,hi⟩:=card_eq_one.mp h
  use i
  apply Subtype.ext
  ext j
  have e:(j∈S.1ᶜ)↔j=i:=by rw [hi];simp
  simp only [mem_compl] at e
  simp only [missing9,mem_erase,mem_univ,and_true]
  tauto

def omitEquiv:J≃RR.Sub 9:=Equiv.ofBijective missing9 ⟨fun _ _=>omit_unique,omit_surj⟩
def eps(i:J):ℝ:=(-1:ℝ)^i.val
theorem eps_squared(i:J):eps i^2=1:=by
  unfold eps;rw [←pow_mul, Nat.mul_comm,pow_mul];norm_num

def star1(b:One):Nine:=fun S=>eps (omitEquiv.symm S)*b (omitEquiv.symm S)
def star9(F:Nine):One:=fun i=> -eps i*F (missing9 i)
def inner1(a b:One):ℝ:=∑i,a i*b i
def inner9(F G:Nine):ℝ:=∑S,F S*G S
def wedge1nine(a:One)(F:Nine):ℝ:=∑i,eps i*a i*F (missing9 i)

theorem star1_omit(b:One)(i:J):star1 b (missing9 i)=eps i*b i:=by
  change eps (omitEquiv.symm (omitEquiv i))*b (omitEquiv.symm (omitEquiv i))=_
  rw [Equiv.symm_apply_apply]

theorem true_hodge1(a b:One):wedge1nine a (star1 b)=inner1 a b:=by
  unfold wedge1nine inner1
  apply Finset.sum_congr rfl
  intro i _
  rw [star1_omit]
  calc _=eps i^2*(a i*b i):=by ring
    _=_:=by rw [eps_squared,one_mul]

theorem true_hodge9(a:One)(F:Nine): -wedge1nine (star9 F) (star1 a)=inner9 F (star1 a):=by
  rw [inner9,←Equiv.sum_comp omitEquiv (fun S=>F S*star1 a S)]
  simp only [wedge1nine,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -(eps i*(-eps i*F (missing9 i))*star1 a (missing9 i))=F (missing9 i)*star1 a (missing9 i)
  calc _=eps i^2*(F (missing9 i)*star1 a (missing9 i)):=by ring
    _=_:=by rw [eps_squared,one_mul]

theorem star_squared(b:One)(F:Nine):star9 (star1 b)=(fun i=> -b i) ∧star1 (star9 F)=(fun S=> -F S):=by
  constructor
  · funext i
    unfold star9
    rw [star1_omit]
    calc _= -eps i^2*b i:=by ring
      _=_:=by rw [eps_squared];ring
  · funext S
    obtain ⟨i,rfl⟩:=omit_surj S
    rw [star1_omit,star9]
    calc _= -eps i^2*F (missing9 i):=by ring
      _=_:=by rw [eps_squared];ring

theorem hodge_isometry(a b:One):inner9 (star1 a) (star1 b)=inner1 a b:=by
  rw [inner9,←Equiv.sum_comp omitEquiv (fun S=>star1 a S*star1 b S)]
  unfold inner1
  apply Finset.sum_congr rfl
  intro i _
  change star1 a (missing9 i)*star1 b (missing9 i)=_
  rw [star1_omit,star1_omit]
  calc _=eps i^2*(a i*b i):=by ring
    _=_:=by rw [eps_squared,one_mul]

/-- The coefficient of i-contraction in the oriented 8-form omitting
p<q has common orientation sign ε_p ε_q times this coefficient.
Every 8-form omitted pair may be counted twice (p,q and q,p), with 1/2
in the norm. This is an exact oriented wedge-basis representation. -/
def interiorPair(b:One)(i p q:J):ℝ:=(if p=i then b q else 0)-(if q=i then b p else 0)
def interiorOriented(b:One)(i p q:J):ℝ:=eps p*eps q*interiorPair b i p q
def contraction9(b:One)(i j:J):ℝ:=1/2*∑p,∑q,interiorOriented b i p q*interiorOriented b j p q

theorem pair_antisym(b:One)(i p q:J):interiorOriented b i p q= -interiorOriented b i q p:=by
  unfold interiorOriented interiorPair
  ring

theorem genuine_contraction9(b:One)(i j:J):
    contraction9 b i j=(if i=j then inner1 b b else 0)-b i*b j:=by
  have e(p q:J):interiorOriented b i p q*interiorOriented b j p q=interiorPair b i p q*interiorPair b j p q:=by
    unfold interiorOriented
    calc _=eps p^2*eps q^2*(interiorPair b i p q*interiorPair b j p q):=by ring
      _=_:=by rw [eps_squared,eps_squared];ring
  have hdiag(i j:J):(∑p:J,∑q:J,(if p=i then b q else 0)*(if p=j then b q else 0))=
      (if i=j then inner1 b b else 0):=by
    by_cases h:i=j
    · subst j
      rw [if_pos rfl]
      calc
        _ = (∑p:J,if p=i then inner1 b b else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp:p=i <;>simp [hp,inner1]
        _=_:=by simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro p _
      apply Finset.sum_eq_zero
      intro q _
      by_cases hp:p=i
      · simp [hp,h]
      · simp [hp]
  have hcross(i j:J):(∑p:J,∑q:J,(if p=i then b q else 0)*(if q=j then b p else 0))=b j*b i:=by
    calc
      _ = (∑p:J,if p=i then b j*b p else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp:p=i <;>simp [hp,mul_ite]
      _=_:=by simp
  have hcross'(i j:J):(∑p:J,∑q:J,(if q=i then b p else 0)*(if p=j then b q else 0))=b j*b i:=by
    rw [Finset.sum_comm]
    exact hcross i j
  have hdiag'(i j:J):(∑p:J,∑q:J,(if q=i then b p else 0)*(if q=j then b p else 0))=
      (if i=j then inner1 b b else 0):=by
    rw [Finset.sum_comm]
    exact hdiag i j
  unfold contraction9
  simp_rw [e,interiorPair,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [hdiag,hdiag',hcross,hcross']
  ring
#print axioms true_hodge1
#print axioms star_squared
#print axioms hodge_isometry
#print axioms genuine_contraction9
end AdS5CFT4.Moduli.IIB.DualInstanton
