import AdS5CFT4.Perturbative.SphereT8Transverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-! First massive spin-two three-point source at rest, from the
literal Lorentz F1 H F2 polarization contraction (Bianchi–Guerrieri
1505.05854 appendix C.2, overall color and vertex coefficient
stripped). We keep spacelike polarization vectors fixed equal at
each two-massless vertex, so the independent massive three-form
polarization vertex (appendix C.1) is zero. The actual massive
source is computed before imposing the spin-two TT projector. -/
noncomputable section
namespace AdS5CFT4.Protected.MassiveSew
open AdS5CFT4.Perturbative.ReggeT8 (V Mat metric dot rankOne F F_pair)
open Matrix Finset
open scoped Classical
abbrev Sp:=Fin 9→ℝ
abbrev Sym:=Matrix (Fin 9) (Fin 9) ℝ

def prod(a b:Sp):ℝ:=∑i:Fin 9,a i*b i
def outer(a b:Sp):Sym:=fun i j=>a i*b j
def beam(E:ℝ)(u:Sp):V:=Fin.cases E (fun i=>E*u i)
def pol(e:Sp):V:=Fin.cases 0 e

lemma inner_eq(a b:Sp):prod a b=prod b a:=by unfold prod;apply sum_congr rfl;intro i _;ring
lemma dot_beams(E D:ℝ)(u v:Sp):dot (beam E u) (beam D v)=E*D*(1-prod u v):=by
 unfold dot metric beam prod
 rw [Fin.sum_univ_succ]
 simp only [Fin.cases_zero,Fin.cases_succ,Fin.succ_ne_zero,if_false,if_true,one_mul]
 calc _=E*D+∑ i:Fin 9,-(E*D*(u i*v i)):=by
         congr 1;apply sum_congr rfl;intro i _;ring
      _=_:=by rw [sum_neg_distrib,←mul_sum];ring
lemma pol_unit(e:Sp)(H:prod e e=1):dot (pol e) (pol e)= -1:=by
 unfold dot metric pol
 rw [Fin.sum_univ_succ]
 simp only [Fin.cases_zero,Fin.cases_succ,Fin.succ_ne_zero,if_false,if_true,one_mul,zero_mul,zero_add,neg_one_mul]
 simp_rw [neg_mul]
 rw [sum_neg_distrib]
 exact congrArg Neg.neg H
lemma beam_pol(E:ℝ)(u e:Sp)(H:prod u e=0):dot (beam E u) (pol e)=0:=by
 unfold dot metric beam pol
 rw [Fin.sum_univ_succ]
 simp only [Fin.cases_zero,Fin.cases_succ,Fin.succ_ne_zero,if_false,if_true,one_mul,mul_zero,zero_add,neg_one_mul]
 calc _=∑ i:Fin 9,-(E*(u i*e i)):=by apply sum_congr rfl;intro i _;ring
      _=0:=by rw [sum_neg_distrib,←mul_sum,show (∑ i:Fin 9,u i*e i)=0 from H,mul_zero,neg_zero]

lemma prod_neg(a b:Sp):prod (-a) b= -prod a b:=by simp [prod,Pi.neg_apply,neg_mul,sum_neg_distrib]
lemma prod_neg_right(a b:Sp):prod a (-b)= -prod a b:=by rw [inner_eq,prod_neg,inner_eq]

def rawSource(E:ℝ)(u e:Sp):Sym:=E^2 • (outer u u+(2:ℝ) • outer e e)
def originalSpatialSource(E:ℝ)(u e:Sp):Sym:=
 (F (beam E u) (pol e)*F (beam E (-u)) (pol e)).submatrix Fin.succ Fin.succ

theorem true_original_source(E:ℝ)(u e:Sp)(U:prod u u=1)(P:prod e e=1)(O:prod u e=0):
 originalSpatialSource E u e=rawSource E u e:=by
 have H:prod (-u) e=0:=by simpa [prod_neg] using O
 have K:dot (beam E u) (beam E (-u))=2*E^2:=by rw [dot_beams,prod_neg_right,U];ring
 unfold originalSpatialSource rawSource
 rw [F_pair _ _ _ (beam_pol E u e O) (beam_pol E (-u) e H) (pol_unit e P),K]
 ext i j
 simp [rankOne,outer,metric,beam,pol,Fin.succ_ne_zero,Pi.neg_apply,Matrix.smul_apply,smul_eq_mul]
 ring

theorem true_reverse_source(E:ℝ)(u e:Sp)(U:prod u u=1)(P:prod e e=1)(O:prod u e=0):
 (F (beam E (-u)) (pol e)*F (beam E u) (pol e)).submatrix Fin.succ Fin.succ=rawSource E u e:=by
 have H:prod (-u) (-u)=1:=by rw [prod_neg,prod_neg_right,U,neg_neg]
 have K:prod (-u) e=0:=by rw [prod_neg,O,neg_zero]
 have E' := true_original_source E (-u) e H P K
 unfold originalSpatialSource at E'
 rw [neg_neg] at E'
 rw [E']
 ext i j
 simp [rawSource,outer,Pi.neg_apply]

/-- The massive rest polarization has zero time row/column.
Its Lorentz mixed-index version is minus the Euclidean spatial
matrix. The overall minus in the accepted disk cubic is retained. -/
def restH(H:Sym):Mat:=fun i j=>Fin.cases 0 (fun i=>Fin.cases 0 (fun j=> -H i j) j) i
def euclideanPair(A B:Sym):ℝ:=∑i:Fin 9,∑j:Fin 9,A i j*B i j
def originalCubic(E:ℝ)(u e:Sp)(H:Sym):ℝ:=
 -Matrix.trace (F (beam E u) (pol e)*restH H*F (beam E (-u)) (pol e))

lemma spatial_trace(H:Sym)(M:Mat):
 Matrix.trace (restH H*M)= -(∑i:Fin 9,∑j:Fin 9,H i j*M j.succ i.succ):=by
 unfold Matrix.trace Matrix.diag
 simp only [Matrix.mul_apply]
 rw [Fin.sum_univ_succ]
 have zeroRow: (∑ j:Fin 10,restH H 0 j*M j 0)=0:=by simp [restH]
 rw [zeroRow,zero_add,←sum_neg_distrib]
 apply sum_congr rfl
 intro i _
 rw [Fin.sum_univ_succ]
 simp [restH,neg_mul,sum_neg_distrib]

theorem actual_cubic_rest(E:ℝ)(u e:Sp)(U:prod u u=1)(P:prod e e=1)(O:prod u e=0)(H:Sym):
 originalCubic E u e H=euclideanPair H (rawSource E u e):=by
 unfold originalCubic
 rw [Matrix.trace_mul_comm,←mul_assoc]
 rw [Matrix.trace_mul_comm (F (beam E (-u)) (pol e)*F (beam E u) (pol e))]
 rw [spatial_trace,neg_neg]
 have T:=true_reverse_source E u e U P O
 unfold euclideanPair
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 have V:=congrArg (fun Z:Sym=>Z j i) T
 change (F (beam E (-u)) (pol e)*F (beam E u) (pol e)) j.succ i.succ=rawSource E u e j i at V
 rw [V]
 simp [rawSource,outer,Matrix.smul_apply,smul_eq_mul,mul_comm]

/-- The literal same-polarization three-form contraction has
two identical vector arguments and vanishes by antisymmetry.
No assertion about distinct polarizations is made. -/
theorem same_pol_three_form_zero(e k:Sp)(C:Fin 9→Fin 9→Fin 9→ℝ)
 (H:∀i j l,C j i l= -C i j l):
 (∑i:Fin 9,∑j:Fin 9,∑l:Fin 9,C i j l*e i*e j*k l)=0:=by
 have A:(∑i:Fin 9,∑j:Fin 9,∑l:Fin 9,C i j l*e i*e j*k l)=
   -(∑i:Fin 9,∑j:Fin 9,∑l:Fin 9,C i j l*e i*e j*k l):=by
  conv_lhs=>rw [sum_comm]
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro l _
  rw [H]
  ring
 linear_combination A/2

#print axioms true_original_source
#print axioms actual_cubic_rest
#print axioms same_pol_three_form_zero
end AdS5CFT4.Protected.MassiveSew
