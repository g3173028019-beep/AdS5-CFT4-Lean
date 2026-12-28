import AdS5CFT4.SUSY.HarmonicIntegratedDensity
/-! The actual full integrated angular operator preserves the
total occupation of every oscillator species (site assignments
alone migrate). Arbitrary independent common diagonal species
phases act on the original two-site Fock, not on auxiliary words.
This includes exact fermion-parity conservation. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators TensorProduct
open AdS5CFT4.Perturbative.HarmonicCut

def uniformPhase (d:BI→ℂ) (e:Fin 4→ℂ) : PairOp :=
  phase (fun q=>d q.2) (fun q=>e q.2)
def letterScale (d:BI→ℂ) (e:Fin 4→ℂ) : Species→ℂ
  | .a i=>d (.inl i)
  | .b i=>d (.inr i)
  | .c i=>e i
def wordScale (d:BI→ℂ) (e:Fin 4→ℂ) (xs:List Leg) : ℂ :=
  (xs.map (fun x=>letterScale d e x.2)).prod

lemma uniform_create (d:BI→ℂ) (e:Fin 4→ℂ) (x:Leg) :
    uniformPhase d e*createOp x=letterScale d e x.2 • (createOp x*uniformPhase d e) := by
  rcases x with ⟨s,a⟩
  cases a with
  | a i=>exact phase_BC (fun q=>d q.2) (fun q=>e q.2) s (.inl i)
  | b i=>exact phase_BC (fun q=>d q.2) (fun q=>e q.2) s (.inr i)
  | c i=>exact phase_FC (fun q=>d q.2) (fun q=>e q.2) s i

theorem uniform_word (d:BI→ℂ) (e:Fin 4→ℂ) (xs:List Leg) :
    uniformPhase d e (wordVal xs)=wordScale d e xs • wordVal xs := by
  induction xs with
  | nil=>simp [uniformPhase,vacuum,wordVal,wordScale]
  | cons x xs IH=>
    have H:=LinearMap.congr_fun (uniform_create d e x) (wordVal xs)
    change uniformPhase d e (createOp x (wordVal xs))=
      letterScale d e x.2 • createOp x (uniformPhase d e (wordVal xs)) at H
    rw [wordVal,H,IH,map_smul,smul_smul]
    rfl

lemma scale_reassign (d:BI→ℂ) (e:Fin 4→ℂ) (xs:List Leg) (y:Sites) (H:xs.length=y.length) :
    wordScale d e (reassign xs y)=wordScale d e xs := by
  induction xs generalizing y with
  | nil=>cases y <;> simp [reassign,wordScale] at *
  | cons x xs IH=>
    cases y with
    | nil=>simp at H
    | cons t y=>
      have E:=IH y (by simpa using H)
      change letterScale d e x.2*wordScale d e (reassign xs y)=letterScale d e x.2*wordScale d e xs
      rw [E]

lemma target_phase (d:BI→ℂ) (e:Fin 4→ℂ) (xs:List Leg) (y:Sites) (hy:y∈otherChoices xs) :
    uniformPhase d e (target xs y)=wordScale d e xs • target xs y := by
  obtain ⟨_,hm⟩:=mem_erase.mp hy
  have E:=scale_reassign d e xs y (size_choice _ _ (List.mem_toFinset.mp hm)).symm
  unfold target
  by_cases P:Perturbative.HarmonicCut.physical (reassign xs y) <;>
    simp [P,uniform_word,E]

theorem integrated_word_phase (d:BI→ℂ) (e:Fin 4→ℂ) (xs:List Leg) :
    uniformPhase d e (integratedWord xs)=wordScale d e xs • integratedWord xs := by
  unfold integratedWord
  simp only [map_add,map_sum,map_smul,uniform_word,smul_add,smul_sum,smul_smul]
  congr 1
  · congr 1
    ring
  · apply sum_congr rfl
    intro y hy
    rw [target_phase d e xs y hy,smul_smul]
    congr 1
    ring

theorem integrated_uniform_phase (d:BI→ℂ) (e:Fin 4→ℂ) :
    integratedH*uniformPhase d e=uniformPhase d e*integratedH := by
  apply basis.ext
  intro o
  simp only [Module.End.mul_apply]
  rw [←actual_basis_word o,uniform_word,map_smul]
  by_cases P:Perturbative.HarmonicCut.physical (basisWord o)
  · rw [actual_integrated_word _ P,integrated_word_phase]
  · rw [actual_basis_word o,integrated_basis,if_neg P,smul_zero,map_zero]

def fermionParity : PairOp := uniformPhase (fun _=>1) (fun _=>-1)

theorem fermionParity_basis (o:Occ) :
    fermionParity (basis o)=(-1:ℂ)^o.2.card • basis o := by
  rw [fermionParity,uniformPhase,actual_phase_diagonal]
  simp [bWeight,fWeight]

theorem integrated_fermionParity : integratedH*fermionParity=fermionParity*integratedH :=
  integrated_uniform_phase _ _

#print axioms scale_reassign
#print axioms integrated_uniform_phase
#print axioms fermionParity_basis
end AdS5CFT4.SUSY.HarmonicPair
