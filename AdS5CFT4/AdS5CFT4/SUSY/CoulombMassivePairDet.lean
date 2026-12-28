import AdS5CFT4.SUSY.CoulombMassiveConservation
import AdS5CFT4.SUSY.ScalarRotation
/-! The actual four-spinor determinant of two massive
legs equals the invariant six-dimensional s_ij, equally
in the chiral and antichiral sectors. Reuse the previously
proved common mathematical Pfaffian congruence, with no
new determinant expansion or massless amplitude input.
-/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.CoulombHelicity
open AdS5CFT4.SUSY.TensorSpin

def joined(L T:Lambda):M4:=fun i j=>![L i 0,L i 1,T i 0,T i 1] j
def symp4:M4:=skew 1 0 0 0 0 1
theorem actual_join_bracket(L T:Lambda):
 joined L T*symp4*(joined L T)ᵀ=bracket L+bracket T:=by
 ext i j
 simp [joined,symp4,skew,bracket,eps2,Matrix.mul_apply,Matrix.vecMul,dotProduct,
  Fin.sum_univ_four,Fin.sum_univ_two] <;>ring
theorem actual_join_pf(L T:Lambda):
 (joined L T).det=pf (bracket L+bracket T):=by
 have S:symp4ᵀ= -symp4:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [symp4,skew]
 have P:Scalar.pf symp4=1:=by norm_num [Scalar.pf,symp4,skew]
 have E:=Scalar.transform_pf (joined L T) symp4 S
 rw [Scalar.transform,actual_join_bracket,P,mul_one] at E
 exact E.symm
lemma same_pf_dual(Z:M4):pf (dual Z)=pf Z:=by
 simp [pf,dual,skew];ring
theorem actual_pair_dets {n:ℕ}(L:Frames n)(p:Fin n→Momentum6)(H:framesPhysical L p)
 (i j:Fin n)(s:Fin 2):
 (joined (L s i) (L s j)).det=(sq6 (add6 (p i) (p j)):ℂ):=by
 rw [actual_join_pf]
 fin_cases s
 · change pf (bracket (L 0 i)+bracket (L 0 j))=_
   rw [(H i).1,(H j).1,←actual_z_add,actual_pf6]
 · change pf (bracket (L 1 i)+bracket (L 1 j))=_
   rw [(H i).2,(H j).2,←dual_add,←actual_z_add,same_pf_dual,actual_pf6]
#print axioms actual_join_pf
#print axioms actual_pair_dets
end AdS5CFT4.SUSY.CoulombHelicity
