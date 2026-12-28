import AdS5CFT4.Perturbative.RNSMatterWick

/-! Actual signed diagonal target metric, with one time
component. Sum the independent RNS matter and gauge-fixing
ghost contractions. Cross-family contractions vanish by
the free kinetic/ghost covariance input. This is the chiral
local stress-tensor OPE, not the complete BRST charge or a
world-sheet action for interacting RR curved backgrounds. -/
noncomputable section
namespace AdS5CFT4.Perturbative.RNS
open Finset

def targetSign {d:ℕ}(i:Fin d):ℂ:=if i.val=0 then -1 else 1

theorem target_sign_sq {d:ℕ}(i:Fin d):targetSign i^2=1:=by
  unfold targetSign
  split <;>norm_num

def colorBoson {d:ℕ}(i j:Fin d)(z w:ℂ):ℂ:=
  if i=j then bosonContr (targetSign i) z w else 0

def colorFermion {d:ℕ}(i j:Fin d)(a b:ℕ)(z w:ℂ):ℂ:=
  if i=j then fermionContr (targetSign i) a b z w else 0

def mixedMatterDouble {d:ℕ}(i j:Fin d)(z w:ℂ):ℂ:=
  matterWeight (targetSign i)*matterWeight (targetSign j)*
    (((moveSign false 0 2*moveSign false 0 1)+
      (moveSign false 0 3*moveSign false 0 1))*colorBoson i j z w*colorBoson i j z w+
      (moveSign true 0 2*moveSign true 0 1)*colorFermion i j 0 0 z w*colorFermion i j 1 1 z w+
      (moveSign true 0 3*moveSign true 0 1)*colorFermion i j 0 1 z w*colorFermion i j 1 0 z w)

theorem mixed_double_measured {d:ℕ}(i j:Fin d)(z w:ℂ):
    mixedMatterDouble i j z w=
      if i=j then (3/4:ℂ)*pole 4 z w else 0:=by
  by_cases h:i=j
  · subst j
    have E:mixedMatterDouble i i z w=
        bosonDouble (targetSign i) z w+fermionDouble (targetSign i) z w:=by
      simp [mixedMatterDouble,colorBoson,colorFermion,bosonDouble,fermionDouble]
      ring
    rw [E,boson_double _ _ _ (target_sign_sq i),fermion_double _ _ _ (target_sign_sq i)]
    simp
    ring
  · simp [mixedMatterDouble,colorBoson,colorFermion,h]

def matterDoubleTotal(d:ℕ)(z w:ℂ):ℂ:=∑i:Fin d,∑j:Fin d,mixedMatterDouble i j z w

theorem actual_matter_fourth_pole(d:ℕ)(z w:ℂ):
    matterDoubleTotal d z w=(d:ℂ)*(3/4)*pole 4 z w:=by
  unfold matterDoubleTotal
  simp_rw [mixed_double_measured]
  simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
  ring

/-- Every inter-color single contraction is similarly zero
unless its actual color covariance is diagonal. The surviving
bilinear jets are the original bosonic/fermionic normal products. -/
def matterSingleTotal {d:ℕ}(r:ℕ)(B P:Fin d→ℕ→ℕ→ℂ):ℂ:=
  ∑i:Fin d,∑j:Fin d,if i=j then bosonSingle (targetSign i) r (B i)+
      fermionSingle (targetSign i) r (P i) else 0

def matterStress {d:ℕ}(B P:Fin d→ℕ→ℕ→ℂ):ℂ:=
  ∑i:Fin d,(bosonT (targetSign i) (B i)+fermionT (targetSign i) (P i))

def matterDerivative {d:ℕ}(B P:Fin d→ℕ→ℕ→ℂ):ℂ:=
  ∑i:Fin d,(bosonT (targetSign i) (jetDerivative (B i))+
    fermionT (targetSign i) (jetDerivative (P i)))

theorem measured_matter_singles {d:ℕ}(B P:Fin d→ℕ→ℕ→ℂ)
    (hB:∀i a b,B i a b=B i b a)(hP:∀i a b,P i a b=-P i b a):
    matterSingleTotal 3 B P=0 ∧ matterSingleTotal 2 B P=2*matterStress B P ∧
      matterSingleTotal 1 B P=matterDerivative B P:=by
  unfold matterSingleTotal matterStress matterDerivative
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have H(i:Fin d):=boson_single_poles (targetSign i) (target_sign_sq i) (B i) (hB i)
  have G(i:Fin d):=fermion_single_poles (targetSign i) (target_sign_sq i) (P i) (hP i)
  simp_rw [(H _).1,(G _).1,(H _).2.1,(G _).2.1,(H _).2.2,(G _).2.2]
  constructor
  · simp
  · constructor
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _;ring
    · trivial

def allStress {d:ℕ}(B P:Fin d→ℕ→ℕ→ℂ)(bc bg:ℕ→ℕ→ℂ):ℂ:=
  matterStress B P+ghostStress 2 bc+ghostStress (3/2) bg

def allDerivative {d:ℕ}(B P:Fin d→ℕ→ℕ→ℂ)(bc bg:ℕ→ℕ→ℂ):ℂ:=
  matterDerivative B P+ghostStressDerivative 2 bc+ghostStressDerivative (3/2) bg

def totalSingular {d:ℕ}(z w:ℂ)(B P:Fin d→ℕ→ℕ→ℂ)(bc bg:ℕ→ℕ→ℂ):ℂ:=
  matterDoubleTotal d z w+
    (∑r:Fin 3,matterSingleTotal (r.val+1) B P*pole (r.val+1) z w)+
      ghostSingularOPE true 2 z w bc+ghostSingularOPE false (3/2) z w bg

theorem actual_total_TT {d:ℕ}(z w:ℂ)(B P:Fin d→ℕ→ℕ→ℂ)(bc bg:ℕ→ℕ→ℂ)
    (hB:∀i a b,B i a b=B i b a)(hP:∀i a b,P i a b=-P i b a):
    totalSingular z w B P bc bg= ((3*(d:ℂ)-30)/4)*pole 4 z w+
      2*allStress B P bc bg*pole 2 z w+allDerivative B P bc bg*pole 1 z w:=by
  have H:=measured_matter_singles B P hB hP
  unfold totalSingular allStress allDerivative
  rw [actual_matter_fourth_pole,measured_ghost_OPE,measured_ghost_OPE]
  simp [Fin.sum_univ_succ,H.1,H.2.1,H.2.2,fermionSign]
  ring

theorem critical_IIB_TT(z w:ℂ)(B P:Fin 10→ℕ→ℕ→ℂ)(bc bg:ℕ→ℕ→ℂ)
    (hB:∀i a b,B i a b=B i b a)(hP:∀i a b,P i a b=-P i b a):
    totalSingular z w B P bc bg=2*allStress B P bc bg*pole 2 z w+
      allDerivative B P bc bg*pole 1 z w:=by
  rw [actual_total_TT z w B P bc bg hB hP]
  norm_num

#print axioms mixed_double_measured
#print axioms measured_matter_singles
#print axioms actual_total_TT
#print axioms critical_IIB_TT
end AdS5CFT4.Perturbative.RNS
