import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Polynomial envelopes for a real continuous quadratically bounded test
Finite-rank eigenvalues have unbounded support. Approximate on a
larger interval [-8,8], then pay for the true tails with an even
power negligible on [-4,4], the actual limiting gap support.
-/
noncomputable section
open Real Set Finset Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.PlanarGap
def coeffMass(p:ℝ[X])(R:ℝ):ℝ:=∑k∈range (p.natDegree+1),|p.coeff k| *R^k
theorem coeffMass_nonnegative(p:ℝ[X]){R:ℝ}(hR:0 ≤ R):0 ≤ coeffMass p R:=
  sum_nonneg (fun i _↦by positivity)
theorem poly_growth_abs(p:ℝ[X]){R z:ℝ}(hR:0 < R)(hz:R≤|z|)(m:ℕ)(hm:p.natDegree≤m):
    |p.eval z|≤coeffMass p R*(|z| /R)^m:=by
  rw [Polynomial.eval_eq_sum_range,coeffMass,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum _)
  intro k hk
  have H:=pow_le_pow_right₀ ((one_le_div hR).2 hz) ((mem_range_succ_iff.mp hk).trans hm)
  rw [abs_mul,abs_pow]
  have E:|z| ^k=R^k*(|z| /R)^k:=by rw [←mul_pow];field_simp
  rw [E,←mul_assoc]
  exact mul_le_mul_of_nonneg_left H (by positivity)

theorem quadratic_tail{g:ℝ→ℝ}{C R z:ℝ}(C0:0 ≤ C)(hR:0 < R)(hz:R≤|z|)
    (H:∀x,|g x|≤C*(1+x^2))(m:ℕ)(hm:2≤m):
    |g z|≤C*(1+R^2)*(|z| /R)^m:=by
  have A:1≤|z| /R:=(one_le_div hR).2 hz
  have B:1≤(|z| /R)^m:=one_le_pow₀ A
  have D:(|z| /R)^2≤(|z| /R)^m:=pow_le_pow_right₀ A hm
  have Z:z^2=R^2*(|z| /R)^2:=by rw [←mul_pow,mul_div_cancel₀ _ hR.ne',sq_abs]
  calc
    _≤C*(1+z^2):=H z
    _≤C*(1+R^2)*(|z| /R)^m:=by
      rw [Z]
      rw [mul_assoc C]
      apply mul_le_mul_of_nonneg_left _ C0
      rw [add_mul,one_mul]
      have E:=mul_le_mul_of_nonneg_left D (sq_nonneg R)
      linarith only [B,E]

/-- Both inequalities are global, and their gap is arbitrarily
small only on the true compact limiting support. -/
theorem quadratic_envelope(g:ℝ→ℝ)(G:Continuous g){C ε:ℝ}(C0:0 ≤ C)
    (D:∀z,|g z|≤C*(1+z^2))(E0:0 < ε):
    ∃ p q:ℝ[X],(∀z,p.eval z≤g z ∧ g z≤q.eval z) ∧
      (∀z,|z|≤4→q.eval z-p.eval z≤4*ε):=by
  obtain ⟨p,P⟩:=exists_polynomial_near_of_continuousOn (-8:ℝ) 8 g G.continuousOn ε E0
  let K:=coeffMass p 8+C*(1+8^2)
  have K0:0 ≤ K:=add_nonneg (coeffMass_nonnegative p (by norm_num)) (by positivity)
  have H: Tendsto (fun m:ℕ↦K*(1/2:ℝ)^(2*m)) atTop (𝓝 0):=by
    have T:Tendsto (fun m:ℕ↦2*m) atTop atTop:=
      tendsto_atTop_mono (fun m↦by change m≤2*m;omega) tendsto_id
    have A:=(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0 ≤ (1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)).comp T
    simpa using A.const_mul K
  obtain ⟨m,L,M⟩:∃m:ℕ,max 1 p.natDegree≤m ∧ K*(1/2:ℝ)^(2*m)≤ε:=by
    obtain ⟨m,h₁,h₂⟩:=((eventually_ge_atTop (max 1 p.natDegree)).and (H.eventually (gt_mem_nhds E0))).exists
    exact ⟨m,h₁,h₂.le⟩
  let e:ℝ[X]:=Polynomial.C ε+Polynomial.C K*(Polynomial.C (1/8)*Polynomial.X)^(2*m)
  have V(z:ℝ):e.eval z=ε+K*(|z| /8)^(2*m):=by
    simp only [e,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    rw [show (1/8:ℝ)*z=z/8 by ring]
    rw [show |z| /8=|z/8| by rw [abs_div,abs_of_nonneg (by norm_num:0 ≤ (8:ℝ))],←abs_pow,
      abs_of_nonneg (by rw [show 2*m=m*2 by omega,pow_mul];exact sq_nonneg _:(0:ℝ)≤(z/8)^(2*m))]
  refine ⟨p-e,p+e,?_,?_⟩
  · intro z
    rw [eval_sub,V,eval_add,V]
    by_cases B:|z|≤8
    · have Z:=abs_le.mp B
      have A:=abs_lt.mp (P z ⟨Z.1,Z.2⟩)
      have N:0 ≤ K*(|z| /8)^(2*m):=by positivity
      constructor <;> linarith
    · have B':8≤|z|:=le_of_not_ge B
      have H₁:=poly_growth_abs p (by norm_num:0 < (8:ℝ)) B' (2*m) (by omega : p.natDegree≤2*m)
      have H₂:=quadratic_tail C0 (by norm_num:0 < (8:ℝ)) B' D (2*m) (by omega)
      have H₃:|p.eval z-g z|≤K*(|z| /8)^(2*m):=by
        calc
          _≤|p.eval z| + |g z|:=abs_sub _ _
          _≤_:=by unfold K;rw [add_mul];exact add_le_add H₁ H₂
      have A:=abs_le.mp H₃
      constructor <;>linarith
  · intro z B
    rw [eval_add,V,eval_sub,V]
    have L':(|z| /8)^(2*m)≤(1/2:ℝ)^(2*m):=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have T:K*(|z| /8)^(2*m)≤ε:=(mul_le_mul_of_nonneg_left L' K0).trans M
    linarith
#print axioms quadratic_envelope
end AdS5CFT4.Localization.PlanarGap
