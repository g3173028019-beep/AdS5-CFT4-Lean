import AdS5CFT4.Moduli.StretchedString
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry.Infinitesimal
open Finset Module
open scoped BigOperators InnerProductSpace
variable {ι:Type*}

theorem gram_jet_of_pair (p w:ι→D3Transverse)(o:ι)(po:p o=0)(wo:w o=0)
 (h:∀a b,inner ℝ (p b-p a) (w b-w a)=0):
 ∀a b,inner ℝ (w a) (p b)+inner ℝ (p a) (w b)=0:=by
 have S(a:ι):inner ℝ (p a) (w a)=0:=by simpa [po,wo] using h o a
 intro a b
 have E:=h a b
 simp only [inner_sub_left,inner_sub_right,S] at E
 rw [real_inner_comm (w a) (p b)] at E
 linarith

theorem gram_jet_rigidity (p w:ι→D3Transverse)(b:Basis (Fin 6) ℝ D3Transverse)(a:Fin 6→ι)
 (B:∀i,b i=p (a i))(G:∀i j,inner ℝ (w i) (p j)+inner ℝ (p i) (w j)=0):
 ∃ A:D3Transverse→ₗ[ℝ] D3Transverse,
   (∀i,A (p i)=w i) ∧ ∀r s,inner ℝ (A r) s+inner ℝ r (A s)=0:=by
 let A:D3Transverse→ₗ[ℝ] D3Transverse:=b.constr ℝ (fun i=>w (a i))
 have AB(i:Fin 6):A (b i)=w (a i):=by simp [A]
 have K(r:D3Transverse)(i:Fin 6):inner ℝ (A r) (b i)+inner ℝ r (w (a i))=0:=by
  calc
   _=inner ℝ (A (∑j,b.repr r j • b j)) (b i)+inner ℝ (∑j,b.repr r j • b j) (w (a i)):=by rw [b.sum_repr]
   _=∑j,b.repr r j*(inner ℝ (w (a j)) (b i)+inner ℝ (b j) (w (a i))):=by
    simp_rw [map_sum,map_smul,sum_inner,real_inner_smul_left,AB,mul_add,sum_add_distrib]
   _=0:=by simp [B,G]
 have H(i:ι):A (p i)=w i:=by
  let z:D3Transverse:=A (p i)-w i
  have Z(j:Fin 6):inner ℝ z (b j)=0:=by
   have D:=K (p i) j
   have E:=G i (a j)
   rw [B j] at D
   unfold z
   rw [inner_sub_left,B j]
   linarith
  have S:inner ℝ z z=0:=by
   calc
    _=inner ℝ z (∑j,b.repr z j • b j):=by rw [b.sum_repr]
    _=0:=by
     rw [inner_sum]
     apply sum_eq_zero; intro j _
     rw [real_inner_smul_right,Z,mul_zero]
  rw [real_inner_self_eq_norm_sq] at S
  have T:‖z‖=0:=by nlinarith [norm_nonneg z]
  exact sub_eq_zero.mp (norm_eq_zero.mp T)
 refine ⟨A,H,?_⟩
 intro r s
 calc
  _=inner ℝ (A r) (∑j,b.repr s j • b j)+inner ℝ r (A (∑j,b.repr s j • b j)):=by rw [b.sum_repr]
  _=∑j,b.repr s j*(inner ℝ (A r) (b j)+inner ℝ r (w (a j))):=by
   simp_rw [map_sum,map_smul,inner_sum,real_inner_smul_right,AB,mul_add,sum_add_distrib]
  _=0:=by simp [K]
theorem pair_motion_rigidity (p w:ι→D3Transverse)(o:ι)(po:p o=0)(wo:w o=0)
 (b:Basis (Fin 6) ℝ D3Transverse)(a:Fin 6→ι)(B:∀i,b i=p (a i))
 (h:∀a b,inner ℝ (p b-p a) (w b-w a)=0):
 ∃ A:D3Transverse→ₗ[ℝ] D3Transverse,
   (∀i,A (p i)=w i) ∧ ∀r s,inner ℝ (A r) s+inner ℝ r (A s)=0 :=
 gram_jet_rigidity p w b a B (gram_jet_of_pair p w o po wo h)
#print axioms pair_motion_rigidity
end AdS5CFT4.Moduli.DistanceGeometry.Infinitesimal
