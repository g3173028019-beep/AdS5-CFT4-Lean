import AdS5CFT4.Protected.QuarterMixedCenterGround
import AdS5CFT4.Protected.CenteredMultiSlotAdjoint
/-! Actual SU(N) light source uses the original trace-free
coordinate projector on each independent X bridge. The heavy
states remain the original two-flavor matrices. Their proven
center-ground property eliminates the additional derivative
terms in every projected insertion, before summation. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open MvPolynomial Finset
open AdS5CFT4.Protected
open AdS5CFT4.Protected.OneBridge (centerRows slotTag slotLower slot_creation_adj inactive_two_tags)
open AdS5CFT4.Perturbative.BargmannTransport

def xProjected{N:ℕ}(e:Edge N)(F:P N):P N:=∑f:Edge N,C (centerRows N e f)*pderiv (false,f) F

lemma x_gradient_ground{N:ℕ}(e:Edge N)(F:P N)(h:centerX F=0):xProjected e F=pderiv (false,e) F:=by
 unfold xProjected
 have S(f:Edge N):C (centerRows N e f)*pderiv (false,f) F=
    (if f=e then pderiv (false,f) F else 0)-
    (if e.1=e.2∧f.1=f.2 then C ((N:ℂ)⁻¹)*pderiv (false,f) F else 0):=by
   by_cases H:f=e
   · subst f;by_cases J:e.1=e.2 <;>simp [centerRows,J,sub_mul]
   · by_cases J:e.1=e.2∧f.1=f.2 <;>simp [centerRows,H,J,sub_mul]
 simp_rw [S,sum_sub_distrib]
 have E:(∑f:Edge N,if f=e then pderiv (false,f) F else 0)=pderiv (false,e) F:=by simp
 rw [E]
 by_cases he:e.1=e.2
 · simp only [he,true_and,if_pos,Fintype.sum_prod_type]
   have J(i:Fin N):(∑j:Fin N,if i=j then C ((N:ℂ)⁻¹)*pderiv (false,i,j) F else 0)=
     C ((N:ℂ)⁻¹)*pderiv (false,i,i) F:=by
     rw [sum_eq_single i]
     · simp
     · intro j hj hne;simp [Ne.symm hne]
     · simp
   simp_rw [J,←mul_sum]
   rw [←centerX,h,mul_zero,sub_zero]
 · simp [he]

def cXi{N:ℕ}(a:Fin 3)(e:Edge N):Joint N:=slotTag a (Traceless.project N (X e))
def cL{N:ℕ}(e f:Edge N)(F:P N):Joint N:=cXi 0 e*(cXi 0 f*rename (tagLeft N) F)
def cR{N:ℕ}(g h:Edge N)(G:P N):Joint N:=cXi 1 g*(cXi 1 h*rename (tagRight N) G)

lemma centered_lower_R{N:ℕ}(e g h:Edge N)(G:P N)(hg:centerX G=0):
 slotLower (0:Fin 3) e (cR g h G)=cR g h (pderiv (false,e) G):=by
 have E(H:Joint N)(I:∀f:Edge N,pderiv (0,f) H=0):
   slotLower (0:Fin 3) e (H*rename (tagRight N) G)=H*rename (tagRight N) (xProjected e G):=by
   unfold slotLower xProjected
   simp_rw [pderiv_mul,I,zero_mul,zero_add,right_derivative,map_sum,map_mul,rename_C,mul_sum]
   apply sum_congr rfl;intro f _;ring
 unfold cR cXi
 rw [←mul_assoc,E _ (inactive_two_tags 0 1 1 (by decide) (by decide) _ _),x_gradient_ground _ _ hg,mul_assoc]

lemma centered_lower_L{N:ℕ}(e:Edge N)(F:P N)(hf:centerX F=0):
 slotLower (1:Fin 3) e (rename (tagLeft N) F)=rename (tagLeft N) (pderiv (false,e) F):=by
 rw [←x_gradient_ground e F hf]
 unfold slotLower xProjected
 simp [left_derivative,map_sum,map_mul,rename_C]

def centeredQuartet{N:ℕ}(e f g h:Edge N)(F G:P N):ℂ:=Gaussian.inner (cL e f F) (cR g h G)

theorem actual_centered_quartet{N:ℕ}(e f g h:Edge N)(F G:P N)(hf:centerX F=0)(hg:centerX G=0):
 centeredQuartet e f g h F G=actualQuartet e f g h F G:=by
 unfold centeredQuartet cL cXi
 rw [slot_creation_adj,centered_lower_R _ _ _ _ hg,
   slot_creation_adj,centered_lower_R _ _ _ _ (center_X_deriv_comm _ _ hg),←inner_conj]
 unfold cR cXi
 rw [slot_creation_adj,centered_lower_L _ _ hf,slot_creation_adj,
    centered_lower_L _ _ (center_X_deriv_comm _ _ hf),inner_conj,actual_quartet_slots]
 rfl

#print axioms actual_centered_quartet
end AdS5CFT4.Protected.QuarterMixed
