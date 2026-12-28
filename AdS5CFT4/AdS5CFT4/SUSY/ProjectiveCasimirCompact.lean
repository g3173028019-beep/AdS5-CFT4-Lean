import AdS5CFT4.SUSY.ProjectiveCasimirWeight

/-! Connect the Casimir Borel ordering to the actual previous
PSU compact twistor matrices, rather than identify abstract
eight scalar labels with physical energy by convention alone.
The projection corrections cancel in every physical Cartan
difference. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.ProjectiveCasimir
open BPS Matrix
def orderVec:I→IX:=![tM 1,tM 0,fP 0,fP 1,fM 0,fM 1,tP 0,tP 1]
theorem order_bij:Function.Bijective orderVec:=by decide
def order:I≃IX:=Equiv.ofBijective orderVec order_bij
def pull:SMat→ₗ[ℂ]Mat where
 toFun X:=fun i j=>X (order i) (order j)
 map_add':=by intro X Y;rfl
 map_smul':=by intro c X;rfl
lemma pull_diag(i:I):pull (diagEntry (order i))=unit i i:=by
 ext k l
 change (diagEntry (order i)) (order k) (order l)=(unit i i) k l
 simp [diagEntry,unit,Matrix.single,Matrix.of_apply,order.injective.eq_iff]
lemma pull_diag_marks:
 pull (diagEntry (tM 1))=unit 0 0 ∧ pull (diagEntry (tM 0))=unit 1 1 ∧
 pull (diagEntry (fP 0))=unit 2 2 ∧ pull (diagEntry (fP 1))=unit 3 3 ∧
 pull (diagEntry (fM 0))=unit 4 4 ∧ pull (diagEntry (fM 1))=unit 5 5 ∧
 pull (diagEntry (tP 0))=unit 6 6 ∧ pull (diagEntry (tP 1))=unit 7 7:=by
 exact ⟨pull_diag 0,pull_diag 1,pull_diag 2,pull_diag 3,pull_diag 4,pull_diag 5,pull_diag 6,pull_diag 7⟩
theorem parity_order(i:I):
 odd i=(match order i with | Sum.inl _=>false | Sum.inr _=>true):=by
 fin_cases i <;>decide
theorem compact_energy:pull energy=(1/2:ℂ) • (D 6+D 7-D 0-D 1):=by
 have ⟨a,b,c,d,e,f,g,h⟩:=pull_diag_marks
 unfold energy
 simp only [Fin.sum_univ_two,map_smul,map_add,map_sub,a,b,g,h,D_def]
 norm_num [sign,odd]
 module
theorem compact_spin_e:pull (Gap.spin false)=(1/2:ℂ) • (D 6-D 7):=by
 have ⟨a,b,c,d,e,f,g,h⟩:=pull_diag_marks
 simp only [Gap.spin,Gap.h,Gap.root,if_false,if_true,ac_formula,map_smul,map_add,map_sub,
  east,ts,fs,sg,D_def]
 norm_num [sign,odd,g,h,f]

theorem compact_spin_w:pull (Gap.spin true)=(1/2:ℂ) • (D 0-D 1):=by
 have ⟨a,b,c,d,e,f,g,h⟩:=pull_diag_marks
 simp only [Gap.spin,Gap.h,Gap.root,if_false,if_true,ac_formula,map_smul,map_add,map_sub,
  west,ts,fs,sg,D_def]
 norm_num [sign,odd,a,b,c]
 module
theorem compact_R:
 pull BPS.h0=D 2-D 3∧pull BPS.h1=D 3-D 4∧pull BPS.h2=D 4-D 5:=by
 have ⟨a,b,c,d,e,f,g,h⟩:=pull_diag_marks
 simp [BPS.h0,BPS.h1,BPS.h2,c,d,e,f,D_def,sign,odd]
 <;>module

#print axioms order_bij
#print axioms compact_energy
#print axioms compact_spin_w
#print axioms compact_R
end AdS5CFT4.SUSY.Super.ProjectiveCasimir
