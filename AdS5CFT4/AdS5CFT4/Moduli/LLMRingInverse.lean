import AdS5CFT4.Moduli.LLMRingMeasuredMoments
import AdS5CFT4.Moduli.LLMBoundaryPowerMoments
/-! For at most N,M given finite black intervals, the first N+M
independently measured radial moments (orders 0,...,N+M−1)
suffice. Pair up the outer boundaries of one family with the
inner boundaries of the other, and conversely. Both are true
multisets of N+M real atoms. Newton + arbitrary finite tests
recover their oriented boundary differences, including collisions
and multiplicity, so recover the half-open black region exactly.
Touching pieces may be presented redundantly; strict gaps give
individual distinct signed boundary sets. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.RingMoments
open Real Set Finset BoundaryMoments
open scoped BigOperators Classical
variable {N M:ℕ}

def outerInner(B:Bands N)(C:Bands M):Fin (N+M)→ℝ:=Fin.addCases B.b C.a
def innerOuter(B:Bands N)(C:Bands M):Fin (N+M)→ℝ:=Fin.addCases B.a C.b

theorem power_comparison(B:Bands N)(C:Bands M)
    (obs:∀k<N+M,readMoment B k=readMoment C k):
    ∀k≤N+M,∑i,outerInner B C i^k=∑i,innerOuter B C i^k:=by
  intro k K
  cases k with
  | zero=>simp
  | succ k=>
    have E:=obs k (by omega)
    rw [measured_formula,measured_formula,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at E
    simp only [outerInner,innerOuter,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right]
    linarith only [E]

theorem oriented_boundary_tests(B:Bands N)(C:Bands M)
    (obs:∀k<N+M,readMoment B k=readMoment C k)(F:ℝ→ℝ):
    (∑i,(F (B.b i)-F (B.a i)))=∑i,(F (C.b i)-F (C.a i)):=by
  have E:=arbitrary_finite_tests (outerInner B C) (innerOuter B C) (power_comparison B C obs) F
  simp only [outerInner,innerOuter,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right] at E
  simp only [Finset.sum_sub_distrib]
  linarith only [E]

theorem black_unique(B:Bands N)(C:Bands M)
    (obs:∀k<N+M,readMoment B k=readMoment C k):black B=black C:=by
  ext z
  have E:=oriented_boundary_tests B C obs (step (‖z‖^2))
  have K: (∑i,(step (‖z‖^2) (B.a i)-step (‖z‖^2) (B.b i)))=
      ∑i,(step (‖z‖^2) (C.a i)-step (‖z‖^2) (C.b i)):=by
    simp only [Finset.sum_sub_distrib] at *
    linarith only [E]
  rw [read_step,read_step] at K
  by_cases H:z∈black B <;>by_cases J:z∈black C <;> simp [H,J] at *

/-- Real boundary equality of the signed atomic distribution is
stronger than equality of unweighted endpoint sets. -/
def atom(t x:ℝ):ℝ:=if x=t then 1 else 0
def strictGaps(B:Bands N):Prop:=∀i j,i≠j→B.b i<B.a j ∨ B.b j<B.a i

theorem lowerInj(B:Bands N):Function.Injective B.a:=by
  intro i j E
  by_contra H
  rcases B.apart i j H with A|A
  · linarith only [A,B.width i,E]
  · linarith only [A,B.width j,E]
theorem upperInj(B:Bands N):Function.Injective B.b:=by
  intro i j E
  by_contra H
  rcases B.apart i j H with A|A
  · linarith only [A,B.width j,E]
  · linarith only [A,B.width i,E]

theorem opposite_disjoint(B:Bands N)(S:strictGaps B)(i j:Fin N):B.a i≠B.b j:=by
  intro E
  by_cases H:i=j
  · subst j
    exact (ne_of_lt (B.width i)) E
  rcases S i j H with K|K
  · linarith only [K,B.width i,B.width j,E]
  · linarith only [K,E]

theorem sum_atom(f:Fin N→ℝ)(inj:Function.Injective f)(t:ℝ):
    (∑i,atom t (f i))=if t∈Finset.univ.image f then 1 else 0:=by
  by_cases H:t∈Finset.univ.image f
  · rw [if_pos H]
    obtain ⟨i,_,E⟩:=mem_image.mp H
    rw [Finset.sum_eq_single i]
    · simp [atom,E]
    · intro j _ ne
      have C:f j≠t:=by intro K;exact ne (inj (K.trans E.symm))
      simp [atom,C]
    · simp
  · rw [if_neg H]
    apply sum_eq_zero
    intro i _
    have C:f i≠t:=by intro E;exact H (mem_image.mpr ⟨i,mem_univ _,E⟩)
    simp [atom,C]

theorem no_both(B:Bands N)(S:strictGaps B)(t:ℝ):
    ¬(t∈Finset.univ.image B.a ∧ t∈Finset.univ.image B.b):=by
  rintro ⟨H,J⟩
  obtain ⟨i,_,E⟩:=mem_image.mp H
  obtain ⟨j,_,F⟩:=mem_image.mp J
  exact opposite_disjoint B S i j (E.trans F.symm)

theorem oriented_edges_unique(B:Bands N)(C:Bands M)(SB:strictGaps B)(SC:strictGaps C)
    (obs:∀k<N+M,readMoment B k=readMoment C k):
    Finset.univ.image B.a=Finset.univ.image C.a ∧ Finset.univ.image B.b=Finset.univ.image C.b:=by
  have eq(t:ℝ):
      (if t∈Finset.univ.image B.b then (1:ℝ) else 0)-(if t∈Finset.univ.image B.a then 1 else 0)=
      (if t∈Finset.univ.image C.b then (1:ℝ) else 0)-(if t∈Finset.univ.image C.a then 1 else 0):=by
    have E:=oriented_boundary_tests B C obs (atom t)
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      sum_atom _ (upperInj B),sum_atom _ (lowerInj B),
      sum_atom _ (upperInj C),sum_atom _ (lowerInj C)] at E
    exact E
  have membership(t:ℝ):
      (t∈Finset.univ.image B.a↔t∈Finset.univ.image C.a) ∧ (t∈Finset.univ.image B.b↔t∈Finset.univ.image C.b):=by
    have H:=eq t
    have D:=no_both B SB t
    have E:=no_both C SC t
    by_cases ba:t∈Finset.univ.image B.a <;>by_cases bb:t∈Finset.univ.image B.b <;>
      by_cases ca:t∈Finset.univ.image C.a <;>by_cases cb:t∈Finset.univ.image C.b <;>
      simp [ba,bb,ca,cb] at * <;>norm_num at H
  exact ⟨Finset.ext (fun t=>(membership t).1),Finset.ext (fun t=>(membership t).2)⟩

#print axioms black_unique
#print axioms oriented_edges_unique
end AdS5CFT4.Moduli.LLM.RingMoments
