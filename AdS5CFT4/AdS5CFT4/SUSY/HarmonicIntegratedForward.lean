import AdS5CFT4.SUSY.HarmonicPairWordAction
/-! The unrotated forward term cancels the unique no-migration
word before any integration. The angular cutoff is a real
finite sum indexed by actual site assignments; no repeated
forward term and no separately divergent integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators
open AdS5CFT4.Perturbative.HarmonicCut

def originalSites (xs:List Leg) : Sites := xs.map Prod.fst

lemma original_in_choices (xs:List Leg) : originalSites xs∈choices xs.length := by
  induction xs with
  | nil=>simp [originalSites,choices]
  | cons x xs IH=>
    rcases x with ⟨p,a⟩
    cases p <;> simp [originalSites,choices,originalSites] at IH ⊢ <;> exact IH

lemma choices_nodup (n:ℕ) : (choices n).Nodup := by
  induction n with
  | zero=>simp [choices]
  | succ n IH=>
    unfold choices
    apply List.Nodup.append (IH.map (fun a b H=>by simpa using H)) (IH.map (fun a b H=>by simpa using H))
    intro x hx hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨a,_,rfl⟩
    rcases hy with ⟨b,_,H⟩
    simp at H

lemma original_reassign (xs:List Leg) : reassign xs (originalSites xs)=xs := by
  induction xs with
  | nil=>rfl
  | cons x xs IH=>rcases x with ⟨p,a⟩;simp [reassign,originalSites] at *;exact IH

lemma moves_eq_zero_iff (xs:List Leg) (y:Sites) (H:xs.length=y.length) :
    moves xs y=0 ↔ y=originalSites xs := by
  induction xs generalizing y with
  | nil=>cases y <;> simp [moves,leftMoves,rightMoves,originalSites] at *
  | cons x xs IH=>
    cases y with
    | nil=>simp at H
    | cons q y=>
      have I:=IH y (by simpa using H)
      rcases x with ⟨p,a⟩
      cases p <;> cases q <;>
        simp [moves,leftMoves,rightMoves,originalSites,List.zip_cons_cons] at I ⊢ <;>
        try exact I

lemma original_stay (xs:List Leg) : stay xs (originalSites xs)=xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs IH=>rcases x with ⟨p,a⟩;cases p <;> simp [stay,originalSites,List.zip_cons_cons] at * <;>omega

lemma original_coef (θ:ℝ) (xs:List Leg) :
    coef θ xs (originalSites xs)=(Real.cos θ:ℂ)^xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs IH=>
    rcases x with ⟨p,a⟩
    change weight θ p p*coef θ xs (originalSites xs)=(Real.cos θ:ℂ)^(xs.length+1)
    rw [IH,weight,if_pos rfl,pow_succ,mul_comm]

def otherChoices (xs:List Leg) : Finset Sites :=
  (choices xs.length).toFinset.erase (originalSites xs)

theorem actual_split_angular (θ:ℝ) (xs:List Leg)
    (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs) :
    angular θ (wordVal xs)=
      (1-(Real.cos θ:ℂ)^xs.length) • wordVal xs-
      ∑y∈otherChoices xs,coef θ xs y •
        (if AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y) then wordVal (reassign xs y) else 0) := by
  rw [physical_word_angular θ xs P,←List.sum_toFinset _ (choices_nodup _)]
  rw [←sum_erase_add _ _ (List.mem_toFinset.mpr (original_in_choices xs)),original_coef,original_reassign]
  simp only [P,if_true,otherChoices]
  have D:((1:ℂ)-(Real.cos θ:ℂ)^xs.length) • wordVal xs=wordVal xs-(Real.cos θ:ℂ)^xs.length • wordVal xs := by
    simpa only [one_smul] using (sub_smul (1:ℂ) ((Real.cos θ:ℂ)^xs.length) (wordVal xs))
  rw [D]
  abel

#print axioms moves_eq_zero_iff
#print axioms choices_nodup
#print axioms actual_split_angular
end AdS5CFT4.SUSY.HarmonicPair
