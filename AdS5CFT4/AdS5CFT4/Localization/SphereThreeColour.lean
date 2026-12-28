import AdS5CFT4.Localization.SphereThreeConnected
import AdS5CFT4.Localization.SphereIndependentTriple
/-! # Exact finite-SU(N) mixed connected three quadratic trace contribution
On the original finite independent adjoint-colour Gaussian
product, center only the Wilson two-rung trace, since the two
holomorphic local quadratic insertions already have mean zero.
Evaluate all repeated/distinct colour triples, then use the usual
Tr(T_a T_b)=δ_ab/2 normalization. The result retains the full
N²−1, not just planar colour. This is a free three-contraction
contribution, not a general interaction correction.
-/
open Complex MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereThreeColour
open SphereThreeGaussian SphereThreeConnected SphereIndependentTriple
open SphereThreeMoment (moment actual_i)

theorem x_i(a:ℝ):Integrable (fun p:State ↦(x a p)^2) measure:=by
  simpa using actual_i a 0 0 0 2 0 0
theorem f_i(a:ℝ):Integrable (centered a) measure:=(x_i a).sub (integrable_const _)
theorem g_i(b:ℝ):Integrable (yy b) measure:=by
  change Integrable (fun p:State ↦(y b p)^2) measure
  simpa using actual_i 0 b 0 0 0 2 0
theorem h_i(d q:ℝ):Integrable (zz d q) measure:=by
  change Integrable (fun p:State ↦(z d q p)^2) measure
  simpa using actual_i 0 0 d q 0 0 2

theorem f_zero(a:ℝ):(∫p:State,centered a p ∂measure)=0:=by
  unfold centered
  rw [integral_sub (x_i a) (integrable_const _)]
  have H:(∫p:State,(x a p)^2 ∂measure)=moment a 0 0 0 2 0 0:=by simp [moment]
  rw [H,wilson_mean,integral_const]
  simp
theorem g_zero(b:ℝ):(∫p:State,yy b p ∂measure)=0:=by
  simpa [yy,moment] using local_mean_y 0 b 0 0
theorem h_zero(d q:ℝ):(∫p:State,zz d q p ∂measure)=0:=by
  simpa [zz,moment] using local_mean_z 0 0 d q

theorem fg_i(a b:ℝ):Integrable (fun p:State ↦centered a p*yy b p) measure:=by
  have H(p:State):centered a p*yy b p=(x a p)^2*(y b p)^2-(a:ℂ)^2*yy b p:=by
    unfold centered yy;ring
  simp_rw [H]
  have I:Integrable (fun p:State ↦(x a p)^2*(y b p)^2) measure:=by simpa using actual_i a b 0 0 2 2 0
  exact I.sub ((g_i b).const_mul _)
theorem fh_i(a d q:ℝ):Integrable (fun p:State ↦centered a p*zz d q p) measure:=by
  have H(p:State):centered a p*zz d q p=(x a p)^2*(z d q p)^2-(a:ℂ)^2*zz d q p:=by
    unfold centered zz;ring
  simp_rw [H]
  have I:Integrable (fun p:State ↦(x a p)^2*(z d q p)^2) measure:=by simpa using actual_i a 0 d q 2 0 2
  exact I.sub ((h_i d q).const_mul _)
theorem gh_i(b d q:ℝ):Integrable (fun p:State ↦yy b p*zz d q p) measure:=by
  simpa [yy,zz] using actual_i 0 b d q 0 2 2
theorem fgh_i(a b d q:ℝ):Integrable (fun p:State ↦centered a p*yy b p*zz d q p) measure:=by
  have H(p:State):centered a p*yy b p*zz d q p=
      (x a p)^2*(y b p)^2*(z d q p)^2-(a:ℂ)^2*(yy b p*zz d q p):=by
    unfold centered yy zz;ring
  simp_rw [H]
  exact (actual_i a b d q 2 2 2).sub ((gh_i b d q).const_mul _)

theorem triple_i {D:ℕ}(i j k:Fin D)(a b d q:ℝ):
    Integrable (fun p:Colors D ↦centered a (p i)*yy b (p j)*zz d q (p k)) (colorMeasure D):=
  product_i i j k (f_i a) (g_i b) (h_i d q) (fg_i a b) (fh_i a d q) (gh_i b d q) (fgh_i a b d q)

theorem triple_value {D:ℕ}(i j k:Fin D)(a b d q:ℝ):
    (∫p:Colors D,centered a (p i)*yy b (p j)*zz d q (p k) ∂colorMeasure D)=
      if i=j ∧ j=k then -8*(a:ℂ)^2*(b:ℂ)*(d:ℂ)*(q:ℂ) else 0:=by
  by_cases H:i=j ∧ j=k
  · obtain ⟨rfl,rfl⟩:=H
    rw [same i (centered a) (yy b) (zz d q) (fgh_i a b d q),actual_connected]
    simp
  · rw [separated i j k (centered a) (yy b) (zz d q) (f_zero a) (g_zero b) (h_zero d q) H,if_neg H]

def qX {D:ℕ}(a:ℝ)(p:Colors D):ℂ:=∑i,centered a (p i)
def qY {D:ℕ}(b:ℝ)(p:Colors D):ℂ:=∑i,yy b (p i)
def qZ {D:ℕ}(d q:ℝ)(p:Colors D):ℂ:=∑i,zz d q (p i)

theorem finite_distrib (D:ℕ)(f g h:Fin D→ℂ):
    (∑i,f i)*(∑j,g j)*(∑k,h k)=∑i,∑j,∑k,f i*g j*h k:=by
  simp only [sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [mul_sum,sum_mul]
  exact Finset.sum_comm

theorem exact_sum(D:ℕ)(a b d q:ℝ):
    (∫p:Colors D,qX a p*qY b p*qZ d q p ∂colorMeasure D)=
      -8*(D:ℂ)*(a:ℂ)^2*(b:ℂ)*(d:ℂ)*(q:ℂ):=by
  unfold qX qY qZ
  have E(p:Colors D): (∑i,centered a (p i))*(∑j,yy b (p j))*(∑k,zz d q (p k))=
      ∑i:Fin D,∑j:Fin D,∑k:Fin D,centered a (p i)*yy b (p j)*zz d q (p k):=by
    exact finite_distrib D (fun i ↦centered a (p i)) (fun j ↦yy b (p j)) (fun k ↦zz d q (p k))
  simp_rw [E]
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦integrable_finsetSum _ (fun k _ ↦triple_i i j k a b d q)))]
  simp only [integral_finsetSum _ (fun j _ ↦integrable_finsetSum _ (fun k _ ↦triple_i _ j k a b d q)),
    integral_finsetSum _ (fun k _ ↦triple_i _ _ k a b d q),triple_value]
  have H(i j:Fin D):(∑k:Fin D,if i=j ∧ j=k then -8*(a:ℂ)^2*(b:ℂ)*(d:ℂ)*(q:ℂ) else 0)=
      if i=j then -8*(a:ℂ)^2*(b:ℂ)*(d:ℂ)*(q:ℂ) else 0:=by
    by_cases A:i=j
    · simp [A,eq_comm (a:=j)]
    · simp [A]
  simp_rw [H,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def connected(N:ℕ)(a b d q:ℝ):ℂ:=
  ∫p:Colors (N^2-1),(qX a p/(4*(N:ℂ)))*(qY b p/2)*(qZ d q p/2) ∂colorMeasure (N^2-1)

theorem physical_colour {N:ℕ}(N0:0<N)(a b d q:ℝ):
    connected N a b d q= -((N:ℂ)^2-1)/(2*N)*(a:ℂ)^2*(b:ℂ)*(d:ℂ)*(q:ℂ):=by
  unfold connected
  simp_rw [div_mul_div_comm,integral_div]
  rw [exact_sum]
  have H:((N^2-1:ℕ):ℂ)=(N:ℂ)^2-1:=by rw [Nat.cast_sub (by have :=pow_pos N0 2;omega : 1≤N^2)];push_cast;rfl
  rw [H]
  field_simp [show (N:ℂ)≠0 by exact_mod_cast N0.ne'] <;>ring

#print axioms physical_colour
end AdS5CFT4.Localization.SphereThreeColour
