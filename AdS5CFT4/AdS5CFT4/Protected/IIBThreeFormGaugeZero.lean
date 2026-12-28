import AdS5CFT4.Protected.IIBThreeFormHarmonicJets
import AdS5CFT4.Protected.IIBThreeFormMass
/-! The constant k=0 angular harmonic has zero angular eigenvalue.
The light signed root m=0 is gauge in the selected constant
polarization sector: each constant coordinate two-form basis
element is the actual exterior derivative of a linear one-form.
This is a local statement, not a global boundary gauge quotient. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
lemma selected_zero: selectedY 0=fun _=>1:=by funext x;simp [selectedY,term,invPower]
theorem constant_angular(L:ℝ)(x:Chart):
 d5 (starFieldS L 1 (d5 (yField (selectedY 0)))) x univ=0:=by
 rw [selected_zero]
 have H:d5 (yField (fun _=>1))=0:=by funext x' J;unfold d5 yField; simp [partDeriv]
 rw [H]
 have E:starFieldS L 1 (0:Field)=0:=by funext y J;simp [starFieldS,starS]
 rw [E];simp [d5,partDeriv]
def primitive(i j:Idx)(c:ℂ):Field:=fun x I=>if I={j} then c*zc i x else 0
lemma primitive_diff(i j:Idx)(c:ℂ)(x:Chart)(I:Slot)(u:Idx):
 partDeriv (fun y=>primitive i j c y I) x u=if I={j} then if i=u then c else 0 else 0:=by
 by_cases H:I={j}
 · unfold primitive
   simp only [H,ite_true]
   rw [pd_const c (zc i) x u (smooth_zc i x),pd_zc]
   split <;>simp_all
 · simp [primitive,H,partDeriv]
theorem constant_basis_exact(i j:Idx)(h:i<j)(c:ℂ)(x:Chart)(I:Slot):
 d5 (primitive i j c) x I=if I={i,j} then c else 0:=by
 unfold d5
 simp_rw [primitive_diff]
 by_cases hi:i∈I
 · rw [sum_eq_single i]
   · simp only [ite_true]
     by_cases H:I.erase i={j}
     · have E:I={i,j}:=by rw [←insert_erase hi,H]
       rw [E]
       simp [before,ne_of_lt h,not_lt_of_ge (le_of_lt h),Finset.filter_insert,Finset.filter_singleton]
     · have N:I≠{i,j}:=by intro E;apply H;rw [E];simp [ne_of_lt h,Ne.symm (ne_of_lt h)]
       simp [H,N]
   · intro u hu ne;simp [Ne.symm ne]
   · intro F;exact (F hi).elim
 · have N:I≠{i,j}:=by intro E;apply hi;rw [E];simp
   rw [if_neg N]
   apply sum_eq_zero;intro u hu
   have ne:i≠u:=by intro e;subst u;exact hi hu
   simp [ne]
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.constant_angular
#print axioms AdS5CFT4.Protected.KK.ThreeForm.constant_basis_exact
