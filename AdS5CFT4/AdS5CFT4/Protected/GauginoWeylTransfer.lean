import AdS5CFT4.Protected.GauginoBilinearWick
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
/-! General separated Euclidean free-Weyl contraction: the antisymmetric
spinor contraction transforms by det P, before all actual colour Wick
contractions. The free Weyl Green function numerator is the actual
quaternionic two-spinor matrix and its determinant is the Euclidean norm
square. No identification of this free bilinear with the full interacting
superdescendant is made. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino
open scoped BigOperators
abbrev SpinTransfer:=Bool→Bool→ℂ
def spinDet(M:SpinTransfer):ℂ:=M false false*M true true-M true false*M false true
def spinBasis {d:ℕ}(M:SpinTransfer)(c:Fin d)(A:Fin 4)(s:Bool):V d:=
 M false s • basis (c,A,false)+M true s • basis (c,A,true)
def spinCreate {d:ℕ}(M:SpinTransfer)(c:Fin d)(A:Fin 4)(s:Bool)(w:F d):F d:=
 ExteriorAlgebra.ι ℂ (spinBasis M c A s)*w
lemma spin_create_read {d:ℕ}(M:SpinTransfer)(c:Fin d)(A:Fin 4)(s:Bool)(w:F d):
 spinCreate M c A s w=M false s • create (c,A,false) w+M true s • create (c,A,true) w:=by
 unfold spinCreate spinBasis create
 simp only [map_add,map_smul,add_mul,smul_mul_assoc]
lemma create_add {d:ℕ}(a:Mode d)(x y:F d):create a (x+y)=create a x+create a y:=by unfold create;rw [mul_add]
def transferColor {d:ℕ}(M:SpinTransfer)(c:Fin d)(A B:Fin 4):F d:=
 spinCreate M c A false (spinCreate M c B true 1)-
 spinCreate M c A true (spinCreate M c B false 1)
theorem original_spin_transfer {d:ℕ}(M:SpinTransfer)(c:Fin d)(A B:Fin 4):
 transferColor M c A B=spinDet M • colorPair c A B:=by
 unfold transferColor spinDet colorPair pair
 simp only [spin_create_read,create_add,create_smul,smul_add,smul_sub,smul_smul,sub_smul]
 module
def transfer (d:ℕ)(M:SpinTransfer)(A B:Fin 4):F d:=∑c:Fin d,transferColor M c A B
lemma transfer_read (d:ℕ)(M:SpinTransfer)(A B:Fin 4):transfer d M A B=spinDet M • E d A B:=by
 unfold transfer E
 simp_rw [original_spin_transfer,Finset.smul_sum]
theorem transferred_wick (d:ℕ)(M:SpinTransfer)(A B C D:Fin 4):
 EBra d A B (transfer d M C D)=
 (2*(d:ℂ)*spinDet M*(kr A C*kr B D+kr A D*kr B C)) • (1:F d):=by
 rw [transfer_read,map_smul,all_colour_wick,smul_smul]
 congr 1;ring
open Complex Real
def radiusSq(x:Fin 4→ℝ):ℝ:=∑i:Fin 4,x i^2
def numer(x:Fin 4→ℝ):SpinTransfer:=fun a b=>match a,b with
 | false,false => x 0+I*x 3
 | false,true => x 2+I*x 1
 | true,false => -x 2+I*x 1
 | true,true => x 0-I*x 3
theorem determinant_numerator(x:Fin 4→ℝ):spinDet (numer x)=(radiusSq x:ℂ):=by
 unfold spinDet numer radiusSq
 push_cast
 simp only [Fin.sum_univ_four]
 linear_combination -((x 3:ℂ)^2+(x 1:ℂ)^2)*I_mul_I
/-- Canonical free Euclidean Weyl propagator. The overall sign may be
reversed by a Weyl convention; its determinant is unchanged. -/
def propagator(x:Fin 4→ℝ):SpinTransfer:=fun a b=>numer x a b/(2*(π:ℂ)^2*(radiusSq x:ℂ)^2)
theorem propagator_determinant(x:Fin 4→ℝ)(hx:0<radiusSq x):
 spinDet (propagator x)=1/(4*(π:ℂ)^4*(radiusSq x:ℂ)^3):=by
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have X:(radiusSq x:ℂ)≠0:=by exact_mod_cast hx.ne'
 have D:=determinant_numerator x
 unfold spinDet propagator
 unfold spinDet at D
 field_simp [P,X] <;>linear_combination 4*D
/-- Separated original free Wick readout, for arbitrary actual displacement. -/
theorem actual_separated_E (d:ℕ)(x:Fin 4→ℝ)(hx:0<radiusSq x)(A B C D:Fin 4):
 EBra d A B (transfer d (propagator x) C D)=
 ((d:ℂ)*(kr A C*kr B D+kr A D*kr B C)/(2*(π:ℂ)^4*(radiusSq x:ℂ)^3)) • (1:F d):=by
 rw [transferred_wick,propagator_determinant _ hx]
 congr 1;ring
end AdS5CFT4.Protected.Gaugino
#print axioms AdS5CFT4.Protected.Gaugino.original_spin_transfer
#print axioms AdS5CFT4.Protected.Gaugino.actual_separated_E
