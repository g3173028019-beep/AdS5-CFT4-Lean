import AdS5CFT4.SUSY.GluonCollinearOccupation
import AdS5CFT4.Perturbative.SL21RationalMixing
/-! Exact regrouping of the original oscillator angular operator
into physical F^{+}_{11} divided-jet pairs. The rational entries
are derived from the previously verified actual angular
coefficients and all site assignments, no assumed Hamiltonian
matrix or generalized-spin formula. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.GluonCollinear
open AdS5CFT4.Perturbative.HarmonicCut
open AdS5CFT4.Perturbative.HarmonicCut.SL21 (angularRat angularRat_real physicalBool physicalBool_true sum_smul_const)
set_option backward.isDefEq.respectTransparency false
def leftDerivative(k l:ℕ)(y:Sites):ℕ:=countB false (reassign (gWord k l) y)
def ang(k l:ℕ)(y:Sites):ℝ:=angularCoeff (leftMoves (gWord k l) y) (rightMoves (gWord k l) y) (stay (gWord k l) y)
def ratAng(k l:ℕ)(y:Sites):ℚ:=angularRat (leftMoves (gWord k l) y) (rightMoves (gWord k l) y) (stay (gWord k l) y)
lemma ratAng_eq(k l:ℕ)(y:Sites):(ratAng k l y:ℂ)=(ang k l y:ℂ):=by
 rw [ang,←angularRat_real];simp [ratAng]
def pickedRat(k l j:ℕ)(y:Sites):ℚ:=
 if physicalBool (reassign (gWord k l) y)=true ∧ leftDerivative k l y=j then ratAng k l y else 0
def entryRat(k l j:ℕ):ℚ:=((choices (gWord k l).length).map (pickedRat k l j)).sum
def actualTerm(k l:ℕ)(y:Sites):Graded:=by
 classical
 exact if physical (reassign (gWord k l) y) then (ang k l y:ℂ) • val (reassign (gWord k l) y) else 0
lemma left_bound(k l:ℕ)(y:Sites)(h:(gWord k l).length=y.length):leftDerivative k l y≤k+l:=by
 have E:countB false (reassign (gWord k l) y)+countB true (reassign (gWord k l) y)=k+l:=by
   rw [countB_split,reassign_totalB _ _ h,gWord_totalB]
 exact Nat.le.intro E
theorem actual_term_read(k l:ℕ)(y:Sites)(h:(gWord k l).length=y.length):
 actualTerm k l y=∑j:Fin (k+l+1),(pickedRat k l j.val y:ℂ) • rawState (k+l) j.val:=by
 classical
 by_cases P:physical (reassign (gWord k l) y)
 · rw [actualTerm,if_pos P,phys_state _ _ _ h P]
   let t:Fin (k+l+1):=⟨leftDerivative k l y,by have H:=left_bound k l y h;omega⟩
   rw [Finset.sum_eq_single t]
   · simp [t,pickedRat,(physicalBool_true _).2 P,ratAng_eq,leftDerivative]
   · intro i _ hi
     have E:leftDerivative k l y≠i.val:=by intro H;apply hi;apply Fin.ext;exact H.symm
     simp [pickedRat,E]
   · simp
 · simp [actualTerm,P,pickedRat,show physicalBool (reassign (gWord k l) y)≠true from fun h=>P ((physicalBool_true _).1 h)]
lemma list_fin_sum{A I V:Type*}[Fintype I][AddCommMonoid V](l:List A)(f:A→I→V):
 (l.map fun a=>∑i:I,f a i).sum=∑i:I,(l.map fun a=>f a i).sum:=by
 induction l with
 | nil=>simp
 | cons a l ih=>simp only [List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib]
lemma list_ratSum(l:List Sites)(k q j:ℕ):
 ((l.map (pickedRat k q j)).sum:ℂ)=(l.map fun y=>(pickedRat k q j y:ℂ)).sum:=by
 induction l with
 | nil=>simp
 | cons y l ih=>simp [ih]
theorem original_read(k l:ℕ):
 action (gWord k l)=∑j:Fin (k+l+1),(entryRat k l j.val:ℂ) • rawState (k+l) j.val:=by
 classical
 unfold action
 have E:(choices (gWord k l).length).map
      (fun y=>if physical (reassign (gWord k l) y) then
         algebraMap ℂ Graded (angularCoeff (leftMoves (gWord k l) y) (rightMoves (gWord k l) y)
          (stay (gWord k l) y):ℂ)*val (reassign (gWord k l) y) else 0)=
      (choices (gWord k l).length).map (actualTerm k l):=by
      apply List.map_congr_left;intro y hy
      simp [actualTerm,ang,Algebra.smul_def]
 rw [E]
 rw [show (choices (gWord k l).length).map (actualTerm k l)=
    (choices (gWord k l).length).map (fun y=>∑j:Fin (k+l+1),
      (pickedRat k l j.val y:ℂ) • rawState (k+l) j.val) by
       apply List.map_congr_left;intro y hy
       exact actual_term_read k l y (size_choice _ y hy).symm]
 rw [list_fin_sum]
 simp_rw [sum_smul_const,←list_ratSum,entryRat]
/-- Change from raw oscillator monomials to the original divided
field derivatives. Overall F normalization common to every pair. -/
def dividedEntry(k l j:ℕ):ℚ:=
 entryRat k l j*((j.factorial:ℚ)*((k+l-j).factorial:ℚ))/((k.factorial:ℚ)*(l.factorial:ℚ))
#print axioms actual_term_read
#print axioms original_read
end AdS5CFT4.SUSY.GluonCollinear
