import AdS5CFT4.Localization.SphereColorProduct
/-! # Actual finite adjoint-colour Gaussian covariance of two quadratic Wilson traces
For the normalized SU(N) fundamental trace with Tr(TᵃTᵇ)=δᵃᵇ/2,
the genuine quadratic Wilson coefficient is the sum of D=N²−1
independent colour squares divided by 4N. This normalization is
the standard free colour-coordinate input. The joint moment below
is computed on the actual finite product of correlated Gaussian
pairs, including the off-diagonal independent-colour terms. It is
not just a symbolic count of the two Wick pairings.
-/
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereGaussianColor
open SphereGaussianPair
def qx {D:ℕ}(a:ℝ)(p:State D):ℝ:=∑i,(x a (p i))^2
def qy {D:ℕ}(b c:ℝ)(p:State D):ℝ:=∑i,(y b c (p i))^2
theorem mean_x(D:ℕ)(a:ℝ):(∫p:State D,qx a p ∂measure D)=(D:ℝ)*a^2:=by
  change (∫p:State D,∑i,(x a (p i))^2 ∂measure D)=_
  rw [integral_finsetSum _ (fun i _ ↦coord_i i (fun p ↦(x a p)^2) (x_sq_i a))]
  simp_rw [coord_integral _ (fun p ↦(x a p)^2) (x_sq_i a),x_sq]
  simp
theorem mean_y(D:ℕ)(b c:ℝ):(∫p:State D,qy b c p ∂measure D)=(D:ℝ)*(b^2+c^2):=by
  change (∫p:State D,∑i,(y b c (p i))^2 ∂measure D)=_
  rw [integral_finsetSum _ (fun i _ ↦coord_i i (fun p ↦(y b c p)^2) (y_sq_i b c))]
  simp_rw [coord_integral _ (fun p ↦(y b c p)^2) (y_sq_i b c),y_sq]
  simp <;>ring
theorem pair_value {D:ℕ}(i j:Fin D)(a b c:ℝ):
    (∫p:State D,(x a (p i))^2*(y b c (p j))^2 ∂measure D)=
      a^2*(b^2+c^2)+(if i=j then 2*a^2*b^2 else 0):=by
  by_cases H:i=j
  · subst j
    rw [coord_integral i (fun p ↦(x a p)^2*(y b c p)^2) (sq_prod_i a b c),sq_prod]
    simp;ring
  · rw [independent H (x_sq_i a) (y_sq_i b c),x_sq,y_sq,if_neg H,add_zero]
theorem pair_i {D:ℕ}(i j:Fin D)(a b c:ℝ):
    Integrable (fun p:State D ↦(x a (p i))^2*(y b c (p j))^2) (measure D):=by
  by_cases H:i=j
  · subst j
    exact coord_i i (fun p ↦(x a p)^2*(y b c p)^2) (sq_prod_i a b c)
  · exact independent_i (D:=D) (i:=i) (j:=j) (f:=fun p:P ↦(x a p)^2) (g:=fun p:P ↦(y b c p)^2) H (x_sq_i a) (y_sq_i b c)
theorem product(D:ℕ)(a b c:ℝ):
    (∫p:State D,qx a p*qy b c p ∂measure D)=(D:ℝ)^2*a^2*(b^2+c^2)+(D:ℝ)*2*a^2*b^2:=by
  unfold qx qy
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦pair_i i j a b c))]
  simp only [integral_finsetSum _ (fun j _ ↦pair_i _ j a b c)]
  simp_rw [pair_value,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
def connected(D:ℕ)(a b c:ℝ):ℝ:=
    (∫p:State D,qx a p*qy b c p ∂measure D)-(∫p:State D,qx a p ∂measure D)*(∫p:State D,qy b c p ∂measure D)
theorem connected_exact(D:ℕ)(a b c:ℝ):connected D a b c=2*(D:ℝ)*(a*b)^2:=by
  unfold connected;rw [product,mean_x,mean_y];ring
def traceX(N:ℕ)(a:ℝ)(p:State (N^2-1)):ℝ:=qx a p/(4*N)
def traceY(N:ℕ)(b c:ℝ)(p:State (N^2-1)):ℝ:=qy b c p/(4*N)
def traceConnected(N:ℕ)(a b c:ℝ):ℝ:=
    (∫p,traceX N a p*traceY N b c p ∂measure (N^2-1))-
      (∫p,traceX N a p ∂measure (N^2-1))*(∫p,traceY N b c p ∂measure (N^2-1))
theorem normalized {N:ℕ}(N0:0<N)(a b c:ℝ):
    traceConnected N a b c=((N:ℝ)^2-1)/(8*(N:ℝ)^2)*(a*b)^2:=by
  unfold traceConnected traceX traceY
  simp_rw [div_mul_div_comm,integral_div]
  have H:=connected_exact (N^2-1) a b c
  unfold connected at H
  have K:((N^2-1:ℕ):ℝ)=(N:ℝ)^2-1:=by
    rw [Nat.cast_sub (show 1≤N^2 from Nat.succ_le_of_lt (pow_pos N0 _))]
    simp
  rw [K] at H
  field_simp [show (N:ℝ)≠0 by positivity]
  linear_combination 8*H
#print axioms independent
#print axioms connected_exact
#print axioms normalized
end AdS5CFT4.Localization.SphereGaussianColor
