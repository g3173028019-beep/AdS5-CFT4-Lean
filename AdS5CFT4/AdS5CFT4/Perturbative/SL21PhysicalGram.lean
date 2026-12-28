import AdS5CFT4.Perturbative.SL21RationalMixing
import AdS5CFT4.SUSY.SingletonRaising

/-! Original word occupation readout into the independently
measured one-site Bargmann/exterior singleton basis, and the
two-site product Gram. The factorial weights are not obtained
by symmetrizing the Hamiltonian matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.SL21
open Complex HarmonicCut
open AdS5CFT4.SUSY.Singleton
open scoped TensorProduct

abbrev BI:=AdS5CFT4.SUSY.Singleton.BI

def countLeg(p:Bool)(k:Species)(w:List Leg):ℕ:=
  (w.filter (fun z=>decide (z=(p,k)))).length

def fermOcc(p:Bool)(w:List Leg):Finset (Fin 4):=
  (w.filterMap fun z=>match z.2 with | .c a=>if z.1=p then some a else none | _=>none).toFinset

def occ(p s t:Bool):Occupation:=
  (Finsupp.single (.inl (0:Fin 2)) (countLeg p (.a 0) (basisWord s t))+
    Finsupp.single (.inr (0:Fin 2)) (countLeg p (.b 0) (basisWord s t)),
    fermOcc p (basisWord s t))

def plainOcc(p s:Bool):Occupation:=
  (Finsupp.single (.inl (0:Fin 2)) (if p= !s then 1 else 0),if p=s then {2,3} else {3})

theorem actual_occ(p s t:Bool):occ p s t=
    (Finsupp.single (.inl (0:Fin 2)) ((if p= !s then 1 else 0)+(if p=t then 1 else 0))+
      Finsupp.single (.inr (0:Fin 2)) (if p=t then 1 else 0),if p=s then {2,3} else {3}):=by
  cases p <;>cases s <;>cases t <;>norm_num [occ,countLeg,fermOcc,basisWord,actualWord] <;>decide +kernel

theorem left_distinct(s t S T:Bool)(e:occ false s t=occ false S T):s=S∧t=T:=by
  have H:=congrArg (fun q:Occupation=>q.1 (.inr 0)) e
  have G:=congrArg (fun q:Occupation=>((2:Fin 4)∈q.2)) e
  simp only [actual_occ,Finsupp.add_apply,Finsupp.single_apply,Sum.inl_ne_inr,ite_false,zero_add,ite_true] at H G
  cases s <;>cases t <;>cases S <;>cases T <;>simp_all

def physState(p s t:Bool):Fock:=basis (occ p s t)
def pairGram(s t S T:Bool):ℂ:=
  gram (physState false s t) (physState false S T)*
    gram (physState true s t) (physState true S T)

def gramDiag(s t:Bool):ℝ:=if s=t then 1 else 2

theorem weight_product(s t:Bool):
    gramWeight (occ false s t)*gramWeight (occ true s t)=gramDiag s t:=by
  cases s <;>cases t <;>
    norm_num [actual_occ,gramWeight,gramDiag,Fintype.prod_sum_type,Fin.prod_univ_two,
      Finsupp.add_apply,Finsupp.single_apply]

theorem measured_gram(s t S T:Bool):
    pairGram s t S T=if s=S∧t=T then (gramDiag s t:ℂ) else 0:=by
  unfold pairGram physState
  rw [gram_basis,gram_basis]
  by_cases h:s=S∧t=T
  · obtain ⟨rfl,rfl⟩:=h
    simp only [if_pos rfl,and_self,if_true]
    rw [←Complex.ofReal_mul,weight_product]
  · have E:occ false s t≠occ false S T:=fun e=>h (left_distinct _ _ _ _ e)
    simp [E,h]

/-- Actual translation generator adds the a and b boson at
the derivative's site t, taking the true no-derivative state
to the occupation read from the six-constituent word. -/
theorem translation_occupied(s t:Bool):
    P 0 0 (basis (plainOcc t s))=physState t s t:=by
  unfold physState plainOcc
  rw [P_basis,actual_occ]
  apply congrArg basis
  apply Prod.ext
  · ext i
    cases s <;>cases t <;>rcases i with i|i <;>fin_cases i <;>
      simp [aStep,bStep,Finsupp.single_apply,Finsupp.add_apply]
  · rfl

theorem unaffected_occupied(s t:Bool):basis (plainOcc (!t) s)=physState (!t) s t:=by
  unfold physState plainOcc
  rw [actual_occ]
  cases s <;>cases t <;>simp

/-- Real two-site tensor-product descendant under P_left+P_right. -/
theorem total_translation(s:Bool):
    (P 0 0 (basis (plainOcc false s)) ⊗ₜ[ℂ] basis (plainOcc true s))+
      (basis (plainOcc false s) ⊗ₜ[ℂ] P 0 0 (basis (plainOcc true s)))=
    (physState false s false ⊗ₜ[ℂ] physState true s false)+
      (physState false s true ⊗ₜ[ℂ] physState true s true):=by
  rw [translation_occupied,translation_occupied]
  have A:=unaffected_occupied s false
  have B:=unaffected_occupied s true
  simpa using congrArg₂ (·+·)
    (congrArg (fun u:Fock=>physState false s false ⊗ₜ[ℂ] u) A)
    (congrArg (fun u:Fock=>u ⊗ₜ[ℂ] physState true s true) B)

#print axioms measured_gram
#print axioms translation_occupied
#print axioms total_translation
end AdS5CFT4.Perturbative.HarmonicCut.SL21
