import AdS5CFT4.Localization.DGWBorelRemainder
import AdS5CFT4.Localization.DGWRankBorelDictionary
/-! All-order measured positive Laplace/Matsubara expansion with a
true global rational remainder on the integration half-line.
This supplies the half-order Gamma Borel–Leroy normalization of
the previously independently identified perturbative observable. -/
noncomputable section
open Real MeasureTheory Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.DGWBorelAllOrder
open DGWRankPolynomial DGWRankBorel DGWRankBorelDictionary MassKernel

def orderCoeff(n k:ℕ):ℝ:=(2/sqrt π)*m k*extract n k*moment (2*k+1)

theorem first_extract_zero {n:ℕ}(N:2≤n):extract n 0=0:=Q_at_zero N

theorem actual_first {n:ℕ}(N:2≤n)(s:ℝ)(S:0 ≤ s):
    actual n s=s*series (rem n 1) 1 s:=by
  unfold actual series radial
  have E(j:ℕ)(r:ℝ):w 0 r*B n (s*r^2/(p j)^2)=
      s/(p j)^2*(w 1 r*rem n 1 (s*r^2/(p j)^2)):=by
    have T:(s*r^2/(p j)^2)≠ -1:=by
      have H:0 ≤ s*r^2/(p j)^2:=by positivity
      linarith
    rw [show B n (s*r^2/(p j)^2)=rem n 0 (s*r^2/(p j)^2) by rfl,
      rem_step n 0 T,first_extract_zero N]
    unfold w;ring
  simp_rw [E,integral_const_mul]
  have A(j:ℕ): (s/(p j)^2*(∫r,w 1 r*rem n 1 (s*r^2/(p j)^2) ∂mu))/p j=
      s*((∫r,w 1 r*rem n 1 (s*r^2/(p j)^2) ∂mu)/(p j)^3):=by ring
  simp_rw [A,tsum_mul_left];ring

theorem term_step {n:ℕ}(N:2≤n)(k j:ℕ){s:ℝ}(S:0 ≤ s):
    radial (rem n k) k j s=extract n k*m k+s/(p j)^2*radial (rem n (k+1)) (k+1) j s:=by
  unfold radial
  have E(r:ℝ):w k r*rem n k (s*r^2/(p j)^2)=
      extract n k*w k r+s/(p j)^2*(w (k+1) r*rem n (k+1) (s*r^2/(p j)^2)):=by
    have T:(s*r^2/(p j)^2)≠ -1:=by
      have H:0 ≤ s*r^2/(p j)^2:=by positivity
      linarith
    rw [rem_step n k T]
    unfold w
    rw [show 2*(k+1)=2*k+2 by omega,pow_add]
    ring
  simp_rw [E]
  rw [integral_add ((w_i k).const_mul _) ((radial_i (rem_measurable n (k+1))
      (fun t T↦rem_bound N (k+1) T) (k+1) j S).const_mul _),
      integral_const_mul,integral_const_mul]
  rfl

theorem series_step {n:ℕ}(N:2≤n){k:ℕ}(K:1≤k){s:ℝ}(S:0 ≤ s):
    series (rem n k) k s=orderCoeff n k+s*series (rem n (k+1)) (k+1) s:=by
  unfold series orderCoeff
  simp_rw [term_step N k _ S,add_div]
  have A:Summable (fun j↦(extract n k*m k)/(p j)^(2*k+1)):=by
    simpa [div_eq_mul_inv] using (sum_moment (by omega:1<2*k+1)).mul_left (extract n k*m k)
  have E(j:ℕ):s/(p j)^2*radial (rem n (k+1)) (k+1) j s/(p j)^(2*k+1)=
      s*(radial (rem n (k+1)) (k+1) j s/(p j)^(2*(k+1)+1)):=by
    rw [show 2*(k+1)+1=2+(2*k+1) by omega,pow_add]
    ring
  simp_rw [E]
  have B:= (sm (rem_measurable n (k+1)) (fun t T↦rem_bound N (k+1) T)
      (by omega:1≤k+1) S).mul_left s
  rw [Summable.tsum_add A B,tsum_mul_left]
  have H:(∑'j,(extract n k*m k)/(p j)^(2*k+1))=(extract n k*m k)*moment (2*k+1):=by
    unfold moment;rw [←tsum_mul_left];congr 1;funext j;ring
  rw [H]
  ring

theorem remainder_limit {n:ℕ}(N:2≤n){k:ℕ}(K:1≤k):
    Tendsto (series (rem n k) k) (𝓝[>] (0:ℝ)) (𝓝 (orderCoeff n k)):=by
  have H:=series_limit (rem_measurable n k) (rem_cont n k)
    (fun t T↦rem_bound N k T) K
  rw [rem_zero] at H
  convert H using 1 <;>unfold orderCoeff <;>ring

theorem actual_expansion {n:ℕ}(N:2≤n)(k:ℕ){s:ℝ}(S:0 ≤ s):
    actual n s=(∑j∈range k,orderCoeff n (j+1)*s^(j+1))+
      s^(k+1)*series (rem n (k+1)) (k+1) s:=by
  induction k with
  |zero=>simpa using actual_first N s S
  |succ k ih=>
    rw [ih,sum_range_succ,series_step N (by omega:1≤k+1) S,pow_succ s (k+1)]
    ring

theorem physical_order_limit {n:ℕ}(N:2≤n)(k:ℕ):
    Tendsto (fun s:ℝ↦(actual n s-(∑j∈range k,orderCoeff n (j+1)*s^(j+1)))/s^(k+1))
      (𝓝[>] 0) (𝓝 (orderCoeff n (k+1))):=by
  apply (remainder_limit N (by omega:1≤k+1)).congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  rw [actual_expansion N k S.out.le]
  field_simp [S.out.ne'] <;>ring

#print axioms actual_expansion
#print axioms physical_order_limit
end AdS5CFT4.Localization.DGWBorelAllOrder
