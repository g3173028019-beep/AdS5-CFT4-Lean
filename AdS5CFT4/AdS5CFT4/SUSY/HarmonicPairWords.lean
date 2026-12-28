import AdS5CFT4.SUSY.HarmonicPairPhysical
import AdS5CFT4.Perturbative.HarmonicWordRotation
/-! Bind the actual two-site Fock rotation to the *existing*
massless-cut word/migration coefficients. The words here act
by genuine creators on the original scalar vacuum; identical
fermionic modes and bosonic repetitions are not free words. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical TensorProduct
open AdS5CFT4.Perturbative.HarmonicCut
abbrev Leg := Perturbative.HarmonicCut.Leg

def createOp (x : Leg) : PairOp :=
  match x.2 with
  | .a i => BC x.1 (.inl i)
  | .b i => BC x.1 (.inr i)
  | .c i => FC x.1 i

def vacuum : PairFock := (1:B BI)⊗ₜ[ℂ](1:F (Fin 4))
def wordVal : List Leg→PairFock
  | [] => vacuum
  | x::xs => createOp x (wordVal xs)

lemma actual_creator_rot (θ : ℝ) (x : Leg) :
    T θ*createOp x=weight θ x.1 false • (createOp (false,x.2)*T θ)+
      weight θ x.1 true • (createOp (true,x.2)*T θ) := by
  obtain ⟨p,i⟩:=x
  cases i with
  | a i => exact creator_bos_rotation θ p (.inl i)
  | b i => exact creator_bos_rotation θ p (.inr i)
  | c i => exact creator_ferm_rotation θ p i

@[simp] lemma rotated_vacuum (θ : ℝ) : T θ vacuum=vacuum := by simp [vacuum]

private lemma linear_list_sum {I M : Type*} [AddCommGroup M] [Module ℂ M]
    (l : List I) (L : M→ₗ[ℂ] M) (f : I→ℂ) (v : I→M) (c : ℂ) :
  c • L (((l.map (fun x=>f x • v x)).sum)) =
     (l.map (fun x=>(c*f x) • L (v x))).sum := by
  induction l with
  | nil => simp
  | cons x xs IH => simp only [List.map_cons,List.sum_cons,map_add,map_smul,smul_add,IH,smul_smul]

theorem actual_word_rotation (θ : ℝ) (xs : List Leg) :
    T θ (wordVal xs) =
      ((choices xs.length).map (fun y=>coef θ xs y • wordVal (reassign xs y))).sum := by
  induction xs with
  | nil => simp [wordVal,choices,coef,reassign]
  | cons x xs IH =>
    change T θ (createOp x (wordVal xs)) = _
    have H := congrArg (fun L : PairOp => L (wordVal xs)) (actual_creator_rot θ x)
    change T θ (createOp x (wordVal xs)) =
      weight θ x.1 false • createOp (false,x.2) (T θ (wordVal xs))+
      weight θ x.1 true • createOp (true,x.2) (T θ (wordVal xs)) at H
    rw [H,IH,linear_list_sum,linear_list_sum]
    simp only [List.length_cons,choices,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    apply congrArg₂ (·+·)
    all_goals apply congrArg List.sum
    all_goals apply List.map_congr_left
    all_goals intro y _
    all_goals rfl

#print axioms actual_word_rotation
end AdS5CFT4.SUSY.HarmonicPair
