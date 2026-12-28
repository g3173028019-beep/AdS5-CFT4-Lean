import AdS5CFT4.Localization.GapLaguerreRank
/-! # A genuine finite-dimensional Jacobi recurrence of the Wilson polynomial
The already checked finite Laguerre derivative-sum identity and literal
coefficient rank shifts give its three term recurrence, with no fitted
zeros and no extra assumption on orthogonal-polynomial measures. -/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.WilsonZeros
open GapRank
def poly (n:ℕ):ℝ[X]:=AP (n+1)
theorem AP_rec (n:ℕ):
    AP (n+2)=(C 2+C ((n+1:ℝ)⁻¹)*X)*AP (n+1)-AP n:=by
  have H:=LP_delta n
  have L(k:ℕ):LP k=AP (k+1)-AP k:=by rw [AP_succ];ring
  rw [L (n+1),L n] at H
  have K:=congrArg (fun f:ℝ[X]↦C ((n+1:ℝ)⁻¹)*f) H
  have M:C ((n+1:ℝ)⁻¹)*C (n+1:ℝ)=1:=by rw [←C_mul,inv_mul_cancel₀ (by positivity)];simp
  simp only [←mul_assoc,M,one_mul] at K
  simp only [map_ofNat]
  linear_combination K
theorem poly_zero:poly 0=1:=by simp [poly,AP]
theorem poly_one:poly 1=X+C 2:=by norm_num [poly,AP,sum_range_succ] <;>ring
theorem poly_rec(n:ℕ):
    poly (n+2)=(C 2+C ((n+2:ℝ)⁻¹)*X)*poly (n+1)-poly n:=by
  have H:=AP_rec (n+1)
  unfold poly
  convert H using 3 <;> push_cast <;> ring
theorem poly_degree(n:ℕ):(poly n).natDegree=n:=by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k K;unfold poly;rw [AP_coeff,Nat.choose_eq_zero_of_lt (by omega:n+1<k+1)];simp
  · apply le_natDegree_of_ne_zero
    unfold poly;rw [AP_coeff,Nat.choose_self];push_cast;positivity
theorem poly_nonzero(n:ℕ):poly n≠0:=by
  intro H
  have J:(poly n).coeff n≠0:=by unfold poly;rw [AP_coeff,Nat.choose_self];push_cast;positivity
  exact J (by rw [H];simp)
theorem poly_pos(n:ℕ){x:ℝ}(X0:0≤x):0<(poly n).eval x:=by
  unfold poly AP
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  have H:=single_le_sum (s:=range (n+1)) (f:=fun k↦((n+1).choose (k+1):ℝ)/(k.factorial:ℝ)*x^k)
    (fun k _↦by positivity) (mem_range.mpr (Nat.succ_pos n))
  simp at H
  exact (by positivity:0<(n:ℝ)+1).trans_le H
def cp(n:ℕ):ℂ[X]:=(poly n).map (algebraMap ℝ ℂ)
def value(n:ℕ)(z:ℂ):ℂ:=(cp n).eval z
theorem value_zero(z:ℂ):value 0 z=1:=by simp [value,cp,poly_zero]
theorem value_one(z:ℂ):value 1 z=z+2:=by simp [value,cp,poly_one]
theorem value_rec(n:ℕ)(z:ℂ):
    value (n+2) z=(2+((n+2:ℝ)⁻¹:ℂ)*z)*value (n+1) z-value n z:=by
  simp [value,cp,poly_rec]
#print axioms poly_rec
#print axioms poly_degree
end AdS5CFT4.Localization.WilsonZeros
