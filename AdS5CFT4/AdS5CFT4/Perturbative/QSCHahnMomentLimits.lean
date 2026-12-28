import AdS5CFT4.Perturbative.QSCHahnMomentBetaBounds

/-! Actual large-spin low even moments of the physical
root empirical distribution, with spin S=n+2:
E[(u/S)²]→1/24, E[(u/S)⁴]→3/640.
The finite Jacobi recurrence and coefficient Newton
identities proved upstream supply the actual finite
roots, and uniform summed remainder bounds justify
the limit. This is not full weak convergence or a
claim about finite-coupling QSC roots. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Filter Finset
open scoped BigOperators Topology

def betaSqSum(n:ℕ):ℝ:=∑j∈range n,jacBeta j^2
def betaAdjSum(n:ℕ):ℝ:=∑j∈range n,jacBeta j*jacBeta (j+1)

theorem actual_sum_error_bound(m:ℕ)(f g:ℕ→ℝ)(B:ℝ)
    (H:∀j∈range m,0≤f j-g j ∧ f j-g j≤B):
    0≤(∑j∈range m,f j)-(∑j∈range m,g j) ∧
    (∑j∈range m,f j)-(∑j∈range m,g j)≤(m:ℝ)*B:=by
  rw [←sum_sub_distrib]
  refine ⟨sum_nonneg (fun j J=>(H j J).1),?_⟩
  calc
    _ ≤ ∑j∈range m,B := sum_le_sum (fun j J=>(H j J).2)
    _ = _ := by simp

theorem leadingBeta_sum(m:ℕ):(∑j∈range m,leadingBeta j)=sumTwo m/16:=by
  unfold leadingBeta sumTwo
  rw [sum_div]

theorem leadingBeta_sq_sum(m:ℕ):(∑j∈range m,leadingBeta j^2)=sumFour m/256:=by
  unfold sumFour
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  unfold leadingBeta
  ring

theorem leadingBeta_adj_sum(m:ℕ):
    (∑j∈range m,leadingBeta j*leadingBeta (j+1))=sumAdjacent m/256:=by
  unfold sumAdjacent
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  unfold leadingBeta
  push_cast
  ring

theorem prefix_error(n:ℕ):
    0≤betaPrefix (n+2)-sumTwo (n+1)/16 ∧
    betaPrefix (n+2)-sumTwo (n+1)/16≤(n:ℝ)+2:=by
  have A:=actual_sum_error_bound (n+1) jacBeta leadingBeta 1 (fun j _=>beta_error_bound j)
  rw [leadingBeta_sum,Nat.cast_succ,mul_one] at A
  have E:betaPrefix (n+2)=∑j∈range (n+1),jacBeta j:=by simp [betaPrefix]
  rw [E]
  exact ⟨A.1,A.2.trans (by linarith)⟩

theorem sq_sum_error(n:ℕ):
    0≤betaSqSum (n+1)-sumFour (n+1)/256 ∧
    betaSqSum (n+1)-sumFour (n+1)/256≤2*((n:ℝ)+2)^3:=by
  have A:=actual_sum_error_bound (n+1) (fun j=>jacBeta j^2) (fun j=>leadingBeta j^2)
    (2*((n:ℝ)+2)^2) (fun j J=>by
      have E:=beta_sq_error_bound j
      have H:(j:ℝ)≤(n:ℝ):=by exact_mod_cast (show j≤n by simpa using J)
      have M:0≤(j:ℝ)+1:=by positivity
      have Q:((j:ℝ)+1)^2≤((n:ℝ)+2)^2:=by
        nlinarith [mul_nonneg (show 0≤(n:ℝ)+2-((j:ℝ)+1) by linarith) (show 0≤(n:ℝ)+2+((j:ℝ)+1) by positivity)]
      exact ⟨E.1,E.2.trans (by linarith)⟩)
  rw [leadingBeta_sq_sum] at A
  change 0≤betaSqSum (n+1)-sumFour (n+1)/256 ∧
    betaSqSum (n+1)-sumFour (n+1)/256≤(↑(n+1):ℝ)*(2*((n:ℝ)+2)^2) at A
  refine ⟨A.1,A.2.trans ?_⟩
  push_cast
  nlinarith [sq_nonneg ((n:ℝ)+2)]

theorem adj_sum_error(n:ℕ):
    0≤betaAdjSum n-sumAdjacent n/256 ∧
    betaAdjSum n-sumAdjacent n/256≤2*((n:ℝ)+2)^3:=by
  have A:=actual_sum_error_bound n (fun j=>jacBeta j*jacBeta (j+1))
    (fun j=>leadingBeta j*leadingBeta (j+1)) (2*((n:ℝ)+2)^2) (fun j J=>by
      have E:=beta_adj_error_bound j
      have H:(j:ℝ)≤(n:ℝ):=by exact_mod_cast (mem_range.mp J).le
      have Q:((j:ℝ)+2)^2≤((n:ℝ)+2)^2:=by
        nlinarith [mul_nonneg (show 0≤(n:ℝ)-(j:ℝ) by linarith) (show 0≤(n:ℝ)+2+((j:ℝ)+2) by positivity)]
      exact ⟨E.1,E.2.trans (by linarith)⟩)
  rw [leadingBeta_adj_sum] at A
  change 0≤betaAdjSum n-sumAdjacent n/256 ∧
    betaAdjSum n-sumAdjacent n/256≤(n:ℝ)*(2*((n:ℝ)+2)^2) at A
  exact ⟨A.1,A.2.trans (by nlinarith [sq_nonneg ((n:ℝ)+2)])⟩

theorem scaled_error_zero(d:ℕ→ℝ)(k:ℕ)(M:ℝ)
    (H:∀ n,0≤d n ∧ d n≤M*((n:ℝ)+2)^k):
    Tendsto (fun n=>d n/((n:ℝ)+2)^(k+2)) atTop (𝓝 0):=by
  have T:=(spin_inv_zero.pow 2).const_mul M
  simp only [zero_pow (by norm_num:2≠0),mul_zero] at T
  apply squeeze_zero (f:=fun n=>d n/((n:ℝ)+2)^(k+2))
    (g:=fun n=>M*(spinInv n)^2) (fun n=>div_nonneg (H n).1 (by positivity)) _ T
  intro n
  have P:0<(n:ℝ)+2:=by positivity
  calc
    _ ≤ M*((n:ℝ)+2)^k/((n:ℝ)+2)^(k+2) := div_le_div_of_nonneg_right (H n).2 (by positivity)
    _ = _ := by unfold spinInv;rw [pow_add];field_simp [P.ne',pow_ne_zero k P.ne']

theorem prefix_scaled:Tendsto (fun n=>betaPrefix (n+2)/((n:ℝ)+2)^3) atTop (𝓝 (1/48)):=by
  have A:=scaled_error_zero (fun n=>betaPrefix (n+2)-sumTwo (n+1)/16) 1 1
    (fun n=>by simpa using prefix_error n)
  have T:=(sumTwo_limit.div_const 16).add A
  have E(n:ℕ):sumTwo (n+1)/((n:ℝ)+2)^3/16+
      (betaPrefix (n+2)-sumTwo (n+1)/16)/((n:ℝ)+2)^3=betaPrefix (n+2)/((n:ℝ)+2)^3:=by ring
  convert T.congr' (Eventually.of_forall E) using 1 <;>norm_num

theorem sq_scaled:Tendsto (fun n=>betaSqSum (n+1)/((n:ℝ)+2)^5) atTop (𝓝 (1/1280)):=by
  have A:=scaled_error_zero (fun n=>betaSqSum (n+1)-sumFour (n+1)/256) 3 2 sq_sum_error
  have T:=(sumFour_limit.div_const 256).add A
  have E(n:ℕ):sumFour (n+1)/((n:ℝ)+2)^5/256+
      (betaSqSum (n+1)-sumFour (n+1)/256)/((n:ℝ)+2)^5=betaSqSum (n+1)/((n:ℝ)+2)^5:=by ring
  convert T.congr' (Eventually.of_forall E) using 1 <;>norm_num

theorem adj_scaled:Tendsto (fun n=>betaAdjSum n/((n:ℝ)+2)^5) atTop (𝓝 (1/1280)):=by
  have A:=scaled_error_zero (fun n=>betaAdjSum n-sumAdjacent n/256) 3 2 adj_sum_error
  have T:=(sumAdjacent_limit.div_const 256).add A
  have E(n:ℕ):sumAdjacent n/((n:ℝ)+2)^5/256+
      (betaAdjSum n-sumAdjacent n/256)/((n:ℝ)+2)^5=betaAdjSum n/((n:ℝ)+2)^5:=by ring
  convert T.congr' (Eventually.of_forall E) using 1 <;>norm_num

theorem physical_scaled_second:
    Tendsto (fun n=>moment (n+2) 2/((n:ℝ)+2)^3) atTop (𝓝 (1/24)):=by
  have A:=prefix_scaled.const_mul 2
  have E(n:ℕ):2*(betaPrefix (n+2)/((n:ℝ)+2)^3)=moment (n+2) 2/((n:ℝ)+2)^3:=by
    rw [physical_second]
    ring
  convert A.congr' (Eventually.of_forall E) using 1 <;>norm_num

theorem physical_scaled_fourth:
    Tendsto (fun n=>moment (n+2) 4/((n:ℝ)+2)^5) atTop (𝓝 (3/640)):=by
  have A:=(sq_scaled.const_mul 2).add (adj_scaled.const_mul 4)
  have E(n:ℕ):2*(betaSqSum (n+1)/((n:ℝ)+2)^5)+4*(betaAdjSum n/((n:ℝ)+2)^5)=
      moment (n+2) 4/((n:ℝ)+2)^5:=by
    rw [physical_fourth]
    unfold betaSqSum betaAdjSum
    ring
  convert A.congr' (Eventually.of_forall E) using 1 <;>norm_num

#print axioms physical_scaled_second
#print axioms physical_scaled_fourth
end AdS5CFT4.Perturbative.QSC.Hahn
