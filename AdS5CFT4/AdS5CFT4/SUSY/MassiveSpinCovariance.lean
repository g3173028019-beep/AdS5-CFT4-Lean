import AdS5CFT4.SUSY.MassiveRestCompleteModes
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
/-! A covariant polarization of the two active positive-central
massive half-BPS pairs. Exchange the two ε indices in the proven
rest brackets, so the oscillator index is the actual two-spinor
rather than the chosen local flavor. The physical rest-frame
spin action on original Q and conjugate Q† is input, and the
pseudoreal SU(2) intertwiner and action on the active combinations
are independently derived below. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open Matrix Finset
open scoped Matrix
def swapSF(i:Charge):Charge:=(i.1,i.2.2,i.2.1)
lemma swapSF_twice(i:Charge):swapSF (swapSF i)=i:=by rcases i with ⟨a,b,c⟩;rfl
lemma swapSF_eq(i j:Charge):swapSF i=swapSF j↔i=j:=by
 constructor
 · intro h;have E:=congrArg swapSF h;simpa only [swapSF_twice] using E
 · rintro rfl;rfl
lemma central_swapSF(z:Two→ℝ)(i j:Charge):central z (swapSF i) (swapSF j)=central z i j:=by
 unfold swapSF central
 split_ifs <;>ring
variable {A:Type*} [Ring A] [Algebra ℂ A]
def swappedRest{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z):RestData (A:=A) M z where
 q i:=D.q (swapSF i)
 qb i:=D.qb (swapSF i)
 mixed i j:=by simp [D.mixed,swapSF_eq]
 same i j:=by rw [D.same,central_swapSF]
 sameBar i j:=by rw [D.sameBar,central_swapSF]
def epsM:Matrix Two Two ℂ:=fun i j=>eps i j
def act2(U:Matrix Two Two ℂ)(v:Two→A)(i:Two):A:=∑j:Two,U i j • v j
lemma act2_mul(U W:Matrix Two Two ℂ)(v:Two→A)(i:Two):
 act2 U (act2 W v) i=act2 (U*W) v i:=by
 unfold act2
 simp_rw [smul_sum,smul_smul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro j _
 rw [Matrix.mul_apply,Finset.sum_smul]
lemma eps_act(v:Two→A)(i:Two):act2 epsM v i=eps i (flip i) • v (flip i):=by
 fin_cases i <;>simp [act2,epsM,eps,flip,Fin.sum_univ_two]
def spinCombination{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(b:Two)(s:Bool)(i:Two):A:=
 (1/2:ℂ) • (D.q (b,i,0)+modeSign s • act2 epsM (fun j=>D.qb (b,j,1)) i)
theorem spin_combination_read{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(b:Two)(s:Bool)(i:Two):
 spinCombination D b s i=lowering (swappedRest D) (b,i) s:=by
 rw [spinCombination,eps_act,smul_smul]
 rfl
theorem spin_combination_car{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(b c i j:Two)(s t:Bool):
 anti (spinCombination D b s i) (raising (swappedRest D) (c,j) t)=
 if (b,i)=(c,j)∧s=t then ((M:ℂ)+modeSign s*(z b:ℂ)) • (1:A) else 0:=by
 rw [spin_combination_read,lower_raise]
theorem eps_determinant(U:Matrix Two Two ℂ):U*epsM*U.transpose=Matrix.det U • epsM:=by
 ext i j
 fin_cases i <;>fin_cases j <;>norm_num [epsM,eps,Matrix.det_fin_two,Matrix.mul_apply,Matrix.transpose_apply,
   Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] <;>ring
theorem eps_intertwiner(U:Matrix Two Two ℂ)(hu:U∈Matrix.specialUnitaryGroup Two ℂ):
 epsM*U.transposeᴴ=U*epsM:=by
 have H:=Matrix.mem_specialUnitaryGroup_iff.mp hu
 have T:U.transpose*U.transposeᴴ=1:=Matrix.mem_unitaryGroup_iff.mp (Matrix.transpose_mem_unitaryGroup_iff.mpr H.1)
 have E:=congrArg (fun X:Matrix Two Two ℂ=>X*U.transposeᴴ) (eps_determinant U)
 rw [H.2,one_smul,mul_assoc,T,mul_one] at E
 exact E.symm
/-- This is explicitly the physical input rotation Q↦UQ, Q†↦bar(U)Q†
in the fixed spinor basis, with bar(U)=U.transposeᴴ. -/
def spinRotateCombination{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)
 (U:Matrix Two Two ℂ)(b:Two)(s:Bool)(i:Two):A:=
 (1/2:ℂ) • (act2 U (fun j=>D.q (b,j,0)) i+
   modeSign s • act2 epsM (act2 U.transposeᴴ (fun j=>D.qb (b,j,1))) i)
theorem spin_covariant{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)
 (U:Matrix Two Two ℂ)(hu:U∈Matrix.specialUnitaryGroup Two ℂ)(b:Two)(s:Bool)(i:Two):
 spinRotateCombination D U b s i=act2 U (spinCombination D b s) i:=by
 unfold spinRotateCombination
 rw [act2_mul,eps_intertwiner U hu,←act2_mul]
 unfold act2 spinCombination
 simp_rw [smul_add,smul_sum,smul_smul]
 rw [←sum_add_distrib]
 apply Finset.sum_congr rfl;intro j _
 congr 1
 · rw [mul_comm]
 · unfold act2
   rw [smul_sum]
   simp_rw [smul_smul]
   apply Finset.sum_congr rfl;intro k _
   congr 1
   ring
#print axioms spin_combination_car
#print axioms eps_determinant
#print axioms eps_intertwiner
#print axioms spin_covariant
end AdS5CFT4.SUSY.MassiveRest
