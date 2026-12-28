import AdS5CFT4.Protected.GaussianIndependentExtraSlot

/-! Creation by an individual coordinate of the genuinely centered
matrix is adjoint to its projected partial derivative, including
the correct color-projector subtraction. On a center-independent
long field polynomial this is the ordinary coordinate derivative.
The slot calculation retains the independent remaining flavors. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.WickReal.Frame (lift_X creation inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right inner_conj)
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def projectedGradient(e:Edge N)(F:P N):P N:=∑f:Edge N,C (centerRows N e f)*pderiv f F

lemma projected_gradient_formula(e:Edge N)(F:P N):projectedGradient e F=
 pderiv e F-(if e.1=e.2 then C ((N:ℂ)⁻¹)*centerDeriv F else 0):=by
 unfold projectedGradient
 have S(f:Edge N):C (centerRows N e f)*pderiv f F=(if f=e then pderiv f F else 0)-
   (if e.1=e.2 ∧ f.1=f.2 then C ((N:ℂ)⁻¹)*pderiv f F else 0):=by
  by_cases h:f=e
  · subst f;by_cases H:e.1=e.2 <;>simp [centerRows,H,sub_mul]
  · by_cases H:e.1=e.2 ∧ f.1=f.2 <;>simp [centerRows,h,H,sub_mul]
 simp_rw [S,sum_sub_distrib]
 have H:(∑f:Edge N,if f=e then pderiv f F else 0)=pderiv e F:=by simp
 rw [H]
 by_cases he:e.1=e.2
 · simp only [he,true_and,if_pos,Fintype.sum_prod_type]
   have J(i:Fin N):(∑j:Fin N,if i=j then C ((N:ℂ)⁻¹)*pderiv (i,j) F else 0)=C ((N:ℂ)⁻¹)*pderiv (i,i) F:=by
     rw [sum_eq_single i]
     · simp
     · intro j hj hne;simp [Ne.symm hne]
     · simp
   simp_rw [J,centerDeriv,mul_sum]
 · simp [he]

lemma projected_gradient_ground(e:Edge N)(F:P N)(h:centerDeriv F=0):projectedGradient e F=pderiv e F:=by
 rw [projected_gradient_formula,h,mul_zero];simp

lemma tag_project_linear(a:Fin 3)(e:Edge N):tag a (Traceless.project N (X e))=
 ∑f:Edge N,C (centerRows N e f)*X (a,f):=by
 rw [←center_sum_rows,lift_X,creation]
 simp only [map_sum,map_mul,tag_X]
 congr 1;funext f
 rw [show tag (N:=N) a (C (centerRows N e f))=C (centerRows N e f) by simp [tag]]

lemma real_center_row(e f:Edge N):conj (centerRows N e f)=centerRows N e f:=by
 unfold centerRows
 split_ifs <;>simp [map_inv₀,map_natCast]

def linearLower(a:Fin 3)(e:Edge N)(G:P3 N):P3 N:=
 ∑f:Edge N,C (centerRows N e f)*pderiv (a,f) G

lemma linear_creation_adj(a:Fin 3)(e:Edge N)(H G:P3 N):
 Gaussian.inner (tag a (Traceless.project N (X e))*H) G=Gaussian.inner H (linearLower a e G):=by
 rw [tag_project_linear,sum_mul,inner_sum_left]
 calc _=∑f:Edge N,Gaussian.inner H (C (centerRows N e f)*pderiv (a,f) G):=by
       apply sum_congr rfl;intro f hf
       rw [mul_assoc,inner_scalarL,real_center_row,actual_adjoint,inner_scalarR]
      _=_:=by unfold linearLower;rw [inner_sum_right]

lemma linear_lower_product(a b:Fin 3)(ha:a≠2)(hab:a≠b)(e:Edge N)(H F:P N):
 linearLower a e (tag b H*spread a F)=tag b H*spread a (projectedGradient e F):=by
 unfold linearLower projectedGradient
 calc _=∑f:Edge N,tag b H*spread a (C (centerRows N e f)*pderiv f F):=by
       apply sum_congr rfl;intro f hf
       rw [partial_diff a b ha hab,map_mul,show spread (N:=N) a (C (centerRows N e f))=C (centerRows N e f) by simp [spread]]
       ring
      _=_:=by rw [map_sum,mul_sum]

theorem tag_project_adjacent(a b:Fin 3)(ha:a≠2)(hab:a≠b)(e:Edge N)(G:P3 N)(H F:P N):
 Gaussian.inner (tag a (Traceless.project N (X e))*G) (tag b H*spread a F)=
 Gaussian.inner G (tag b H*spread a (projectedGradient e F)):=by
 rw [linear_creation_adj,linear_lower_product a b ha hab]


theorem ring_slot_pair(e:Edge N)(F:P N)(H:centerDeriv F=0):
 Gaussian.inner (tag 0 (Traceless.project N (X e))*spread 1 F) (tag 1 (Traceless.project N (X e))*spread 0 F)=
 Gaussian.inner (pderiv e F) (pderiv e F):=by
 rw [tag_project_adjacent 0 1 (by decide) (by decide),projected_gradient_ground e F H]
 have E:Gaussian.inner (tag 1 (Traceless.project N (X e))*spread 0 (pderiv e F)) (spread 1 F)=
  Gaussian.inner (spread 0 (pderiv e F)) (spread 1 (projectedGradient e F)):=by
   simpa using tag_project_adjacent 1 0 (by decide) (by decide) e (spread 0 (pderiv e F)) (1:P N) F
 rw [←inner_conj,E,projected_gradient_ground e F H,inner_conj,shared_flavor_pair]

#print axioms tag_project_adjacent
#print axioms ring_slot_pair
end AdS5CFT4.Protected.OneBridge
