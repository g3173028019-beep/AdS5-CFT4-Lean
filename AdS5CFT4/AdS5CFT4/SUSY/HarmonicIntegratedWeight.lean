import AdS5CFT4.SUSY.HarmonicIntegratedForward
/-! Exact cancellation of the apparently singular real angular
weight at the forward endpoint. On each physical word every
nontrivial allowed migration has even positive move number.
The resulting finite coefficient functions are globally
continuous trigonometric polynomials (also at sin θ=0). -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators
open AdS5CFT4.Perturbative.HarmonicCut

def measureW (θ:ℝ) : ℂ := (2*(Real.cos θ/Real.sin θ):ℝ)

def regularDiag (n:ℕ) (θ:ℝ) : ℝ :=
  ∑ k∈range n,2*Real.sin θ*Real.cos θ^(2*k+1)

def regularOff (xs:List Leg) (y:Sites) (θ:ℝ) : ℝ :=
  ((-1:ℝ)^leftMoves xs y)*2*Real.sin θ^(moves xs y-1)*Real.cos θ^(stay xs y+1)

def target (xs:List Leg) (y:Sites) : PairFock :=
  if AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y) then wordVal (reassign xs y) else 0

def regularWord (xs:List Leg) (θ:ℝ) : PairFock :=
  (regularDiag (xs.length/2) θ:ℂ) • wordVal xs-
    ∑ y∈otherChoices xs,(regularOff xs y θ:ℂ) • target xs y

lemma physical_even_length (xs:List Leg) (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs) :
    xs.length=2*(xs.length/2) := by
  have H:=parity_length xs
  rw [P.1,P.2] at H
  omega

lemma other_moves_pos (xs:List Leg) (y:Sites) (hy:y∈otherChoices xs) : 0<moves xs y := by
  obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hy
  exact Nat.pos_of_ne_zero (fun H=>hne ((moves_eq_zero_iff xs y (size_choice _ _ (List.mem_toFinset.mp hm)).symm).mp H))

lemma other_moves_even (xs:List Leg) (y:Sites) (hy:y∈otherChoices xs)
    (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs)
    (Q:AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y)) :
    ∃p q:ℕ,moves xs y=2*(p+1) ∧ stay xs y=2*q := by
  obtain ⟨p,q,hp,hq⟩:=even_occupations xs y
    (size_choice _ _ (List.mem_toFinset.mp (Finset.mem_erase.mp hy).2)).symm P Q
  have H:=other_moves_pos xs y hy
  have hp':p≠0 := by omega
  obtain ⟨p',rfl⟩:=Nat.exists_eq_succ_of_ne_zero hp'
  exact ⟨p',q,by simpa [Nat.succ_eq_add_one] using hp,hq⟩

lemma diag_read (xs:List Leg) (θ:ℝ) (S:Real.sin θ≠0)
    (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs) :
    measureW θ*(1-(Real.cos θ:ℂ)^xs.length)=(regularDiag (xs.length/2) θ:ℂ) := by
  have H:=diagonal_physical (xs.length/2) S
  change regularDiag (xs.length/2) θ=2*(Real.cos θ/Real.sin θ)*(1-Real.cos θ^(2*(xs.length/2))) at H
  rw [←physical_even_length xs P] at H
  unfold measureW
  exact_mod_cast H.symm

lemma off_read (xs:List Leg) (y:Sites) (θ:ℝ) (S:Real.sin θ≠0) (h:0<moves xs y) :
    measureW θ*coef θ xs y=(regularOff xs y θ:ℂ) := by
  unfold measureW regularOff
  rw [marked_word]
  change ((2*(Real.cos θ/Real.sin θ):ℝ):ℂ)*((-1:ℂ)^leftMoves xs y*(Real.sin θ:ℂ)^(moves xs y)*(Real.cos θ:ℂ)^stay xs y)=_
  have hn : (Real.sin θ:ℂ)≠0 := by exact_mod_cast S
  rw [←Nat.sub_add_cancel (show 1≤moves xs y by omega),pow_succ]
  push_cast
  have hn':Complex.sin (θ:ℂ)≠0 := by simpa only [Complex.ofReal_sin] using hn
  field_simp [hn,hn']
  ring

theorem actual_regular_angular (xs:List Leg) (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs) (θ:ℝ) :
    measureW θ • angular θ (wordVal xs)=regularWord xs θ := by
  by_cases S:Real.sin θ=0
  · have Hd:regularDiag (xs.length/2) θ=0 := by simp [regularDiag,S]
    have Ho (y:Sites) (hy:y∈otherChoices xs) : (regularOff xs y θ:ℂ) • target xs y=0 := by
      by_cases Q:AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y)
      · obtain ⟨p,q,hp,hq⟩:=other_moves_even xs y hy P Q
        have H:moves xs y-1≠0 := by omega
        simp [regularOff,S,zero_pow H]
      · simp [target,Q]
    have HM : measureW θ=0 := by simp [measureW,S]
    rw [HM,zero_smul,regularWord,Hd]
    simp only [Complex.ofReal_zero,zero_smul,zero_sub,neg_eq_zero]
    rw [sum_eq_zero Ho,neg_zero]
  · rw [actual_split_angular θ xs P,smul_sub,smul_sum,smul_smul,diag_read xs θ S P]
    unfold regularWord
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [smul_smul,off_read xs y θ S (other_moves_pos xs y hy)]
    rfl

lemma regularDiag_continuous (n:ℕ) : Continuous (regularDiag n) := by unfold regularDiag; fun_prop
lemma regularOff_continuous (xs:List Leg) (y:Sites) : Continuous (regularOff xs y) := by unfold regularOff;fun_prop

#print axioms actual_regular_angular
#print axioms regularDiag_continuous
#print axioms regularOff_continuous
end AdS5CFT4.SUSY.HarmonicPair
