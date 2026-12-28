import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
/-! A genuinely fermionic finite-colour free Wick realization of the symmetric
R-tensor E^{AB}=Tr(lambda^{A alpha}lambda^B_alpha). The canonical adjoint
colour frame and free Euclidean Weyl contraction are the physical inputs;
the spin, colour and exchange terms below are evaluated by exterior-algebra
creation and contraction. This does not identify the fully interacting
superconformal descendant (which may include scalar commutators). -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino
open scoped BigOperators
abbrev Mode (d:ℕ):=Fin d × Fin 4 × Bool
abbrev V (d:ℕ):=Mode d→ℂ
abbrev F (d:ℕ):=ExteriorAlgebra ℂ (V d)
def kr {α:Type*} [DecidableEq α] (i j:α):ℂ:=if i=j then 1 else 0
def basis {d:ℕ}(i:Mode d):V d:=fun j=>kr i j
def create {d:ℕ}(i:Mode d)(w:F d):F d:=ExteriorAlgebra.ι ℂ (basis i)*w
def remove {d:ℕ}(i:Mode d):F d→ₗ[ℂ]F d:=CliffordAlgebra.contractLeft (LinearMap.proj (R:=ℂ) (φ:=fun _ :Mode d=>ℂ) i)
lemma kr_transpose {α:Type*} [DecidableEq α](i j:α):kr i j=kr j i:=by by_cases H:i=j <;>simp [kr,H,eq_comm]
lemma car {d:ℕ}(i j:Mode d)(w:F d):remove i (create j w)=kr i j • w-create j (remove i w):=by
 unfold remove create
 rw [CliffordAlgebra.contractLeft_ι_mul]
 simp [basis,kr_transpose]
lemma vacuum {d:ℕ}(i:Mode d):remove i (1:F d)=0:=by unfold remove;simp only [CliffordAlgebra.contractLeft_one]
lemma exchange {d:ℕ}(i j:Mode d)(w:F d):create i (create j w)+create j (create i w)=0:=by
 unfold create;rw [←mul_assoc,←mul_assoc,←add_mul,ExteriorAlgebra.ι_add_mul_swap,zero_mul]
def pair {d:ℕ}(i j:Mode d):F d:=create i (create j 1)
lemma pair_exchange {d:ℕ}(i j:Mode d):pair i j= -pair j i:=by exact eq_neg_of_add_eq_zero_left (exchange i j 1)
lemma oneWick {d:ℕ}(a b:Mode d):remove a (create b 1)=kr a b • (1:F d):=by
 rw [car,vacuum];simp [create]
lemma create_smul {d:ℕ}(a:Mode d)(c:ℂ)(x:F d):create a (c • x)=c • create a x:=by unfold create;exact mul_smul_comm _ _ _
lemma pairWick {d:ℕ}(a b c e:Mode d):
 remove b (remove a (pair c e))=(kr a c*kr b e-kr a e*kr b c) • (1:F d):=by
 unfold pair
 rw [car,oneWick,create_smul]
 simp only [map_sub,map_smul,oneWick,smul_smul,←sub_smul]

def colorPair {d:ℕ}(c:Fin d)(A B:Fin 4):F d:=
 pair (c,A,false) (c,B,true)-pair (c,A,true) (c,B,false)
def colorBra {d:ℕ}(c:Fin d)(A B:Fin 4):F d→ₗ[ℂ]F d:=
 (remove (c,B,true)).comp (remove (c,A,false))-(remove (c,B,false)).comp (remove (c,A,true))
def E (d:ℕ)(A B:Fin 4):F d:=∑c:Fin d,colorPair c A B
def EBra (d:ℕ)(A B:Fin 4):F d→ₗ[ℂ]F d:=∑c:Fin d,colorBra c A B
lemma color_symmetric {d:ℕ}(c:Fin d)(A B:Fin 4):colorPair c A B=colorPair c B A:=by
 unfold colorPair
 rw [pair_exchange (c,A,false) (c,B,true),pair_exchange (c,A,true) (c,B,false)]
 abel
theorem E_symmetric (d:ℕ)(A B:Fin 4):E d A B=E d B A:=by
 unfold E;apply Finset.sum_congr rfl;intro c _;exact color_symmetric c A B
lemma mode_kr {d:ℕ}(c e:Fin d)(A B:Fin 4)(s t:Bool):
 kr ((c,A,s):Mode d) (e,B,t)=kr c e*kr A B*kr s t:=by
 by_cases H:c=e <;>by_cases I:A=B <;>by_cases J:s=t <;>simp [kr,H,I,J]
lemma colorWick {d:ℕ}(c e:Fin d)(A B C D:Fin 4):
 colorBra c A B (colorPair e C D)=
 (if c=e then 2*(kr A C*kr B D+kr A D*kr B C) else 0) • (1:F d):=by
 unfold colorBra colorPair
 simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,pairWick]
 simp only [←sub_smul]
 congr 1
 simp_rw [mode_kr]
 by_cases H:c=e <;>simp [H,kr] <;>ring

theorem all_colour_wick (d:ℕ)(A B C D:Fin 4):
 EBra d A B (E d C D)=(2*(d:ℂ)*(kr A C*kr B D+kr A D*kr B C)) • (1:F d):=by
 unfold EBra E
 simp only [LinearMap.sum_apply,map_sum,colorWick]
 simp_rw [←Finset.sum_smul]
 congr 1
 classical
 simp [Finset.sum_ite_eq,Finset.sum_const,nsmul_eq_mul]
 ring
end AdS5CFT4.Protected.Gaugino
#print axioms AdS5CFT4.Protected.Gaugino.E_symmetric
#print axioms AdS5CFT4.Protected.Gaugino.all_colour_wick
