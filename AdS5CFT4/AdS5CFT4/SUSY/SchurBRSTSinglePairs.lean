import AdS5CFT4.SUSY.SchurBRSTJacobi
/-! Four actual single pairings of the cubic ghost current self-OPE.
After each cross δ contraction the remaining b/c factors retain the
literal ordered slots. Sorting uses the exterior algebra, cyclic
Jacobi then kills the normal-order coefficient at this order.
The final theorem concerns the displayed Wick singular residues,
not construction of a vertex algebra on a completed Hilbert space. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset
lemma b_c_anticomm {D:ℕ}(i j:Fin D):b i*c0 j= -(c0 j*b i):=by
 unfold b c0;exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma actual_sort {D:ℕ}(i j k l:Fin D):
 c0 k*b l*c0 i*c0 j=triple i j k*b l:=by
 calc _=c0 k*(b l*c0 i)*c0 j:=by noncomm_ring
      _=c0 k*(-(c0 i*b l))*c0 j:=by rw [b_c_anticomm l i]
      _= -(c0 k*c0 i*(b l*c0 j)):=by noncomm_ring
      _=triple k i j*b l:=by rw [b_c_anticomm l j];unfold triple;noncomm_ring
      _=_:=by rw [triple_cyclic k i j]
def sing1 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):GAlg D:=
 ∑i,∑j,∑k,∑a,(singleSign 0 5*F a k l*F i j a) • (c0 k*b l*c0 i*c0 j)
def sing2 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):GAlg D:=
 ∑i,∑j,∑k,∑a,(singleSign 1 5*F k a l*F i j a) • (c0 k*b l*c0 i*c0 j)
def sing3 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):GAlg D:=
 ∑i,∑j,∑k,∑a,(singleSign 2 3*F i j a*F a k l) • (triple i j k*b l)
def sing4 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):GAlg D:=
 ∑i,∑j,∑k,∑a,(singleSign 2 4*F i j a*F k a l) • (triple i j k*b l)
theorem sing1_read {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):sing1 F l=cubicSimple F l:=by
 unfold sing1 cubicSimple jj
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 apply sum_congr rfl;intro k _
 rw [Finset.sum_smul]
 apply sum_congr rfl;intro a _
 rw [actual_sort,actual_single_signs.1]
 congr 1;ring
theorem sing2_read {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D)
 (H:∀a b c,F a b c= -F b a c):sing2 F l=cubicSimple F l:=by
 unfold sing2 cubicSimple jj
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 apply sum_congr rfl;intro k _
 rw [Finset.sum_smul]
 apply sum_congr rfl;intro a _
 rw [actual_sort,actual_single_signs.2.1,H k a l]
 congr 1;ring
theorem sing3_read {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):sing3 F l=cubicSimple F l:=by
 unfold sing3 cubicSimple jj
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 apply sum_congr rfl;intro k _
 rw [Finset.sum_smul]
 simp [actual_single_signs.2.2.1]
theorem sing4_read {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D)
 (H:∀a b c,F a b c= -F b a c):sing4 F l=cubicSimple F l:=by
 unfold sing4 cubicSimple jj
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 apply sum_congr rfl;intro k _
 rw [Finset.sum_smul]
 apply sum_congr rfl;intro a _
 rw [actual_single_signs.2.2.2,H k a l]
 congr 1;ring
def literalSimple {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ):GAlg D:=
 (1/4:ℝ) • ∑l,(sing1 F l+sing2 F l+sing3 F l+sing4 F l)
theorem literal_simple_zero {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,F a b c= -F b a c)
 (Jac:∀i j k l,jj F i j k l+jj F j k i l+jj F k i j l=0):
 literalSimple F=0:=by
 unfold literalSimple
 simp_rw [sing1_read,sing2_read F _ H,sing3_read,sing4_read F _ H]
 have Z(l:Fin D):cubicSimple F l=0:=cubic_simple_zero F l (fun i j k=>Jac i j k l)
 simp [Z]
/-- Explicit residue package for an affine-matter realization with
adjoint ghost indices and a Jacobi-closed bracket. -/
theorem selected_brst_residues {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,F a b c= -F b a c)
 (Jac:∀i j k l,jj F i j k l+jj F j k i l+jj F k i j l=0)
 (J:Fin D→GAlg D)(i j:Fin D):
 literalSimple F=0 ∧ matterSimple F J+matterCross F J+matterCross F J=0 ∧
 gaugeWick eps false (adMat F i) (adMat F j)+literalCubic F i j=0:=
 ⟨literal_simple_zero F H Jac,actual_cross_cancel F J,literal_central_cancel F H i j⟩
theorem actual_su2_residues (J:I→GAlg 3)(i j:I):
 literalSimple fstr=0 ∧ matterSimple fstr J+matterCross fstr J+matterCross fstr J=0 ∧
 gaugeWick eps false (adMat fstr i) (adMat fstr j)+literalCubic fstr i j=0:=
 selected_brst_residues fstr actual_adjoint_su2_skew actual_su2_jacobi J i j
#print axioms literal_simple_zero
#print axioms selected_brst_residues
#print axioms actual_su2_residues
end AdS5CFT4.SUSY.Schur
