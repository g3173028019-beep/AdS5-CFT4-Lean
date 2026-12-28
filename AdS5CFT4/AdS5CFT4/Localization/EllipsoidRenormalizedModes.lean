import AdS5CFT4.Localization.EllipsoidModeCancellation
import Mathlib.Topology.Algebra.Order.Field
/-! # Root and Cartan cancellation with the same true edge normalization
Individual Upsilon double products are not convergent. At the
mass-tuned pair, exact finite mode telescoping isolates a root-
independent multiplicative edge. Remove it before taking the
cutoff to infinity, and the root pair becomes precisely z².
The Cartan single factor removes the one zero mode from the
numerator and uses the identical edge normalization to first
power. Its normalized ratio is 1 at every positive cutoff,
rather than dropping a b-dependent Cartan determinant.
-/
open Real Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidRenormalizedModes
open EllipsoidModeCancellation

def edge(b:ℝ)(M K:ℕ):ℝ:=((M:ℝ)*b)*(K/b)/(M*b+K/b)
def clean(b:ℝ)(m n:ℕ):ℝ:=if m=0 ∧ n=0 then 1 else level b m n
theorem clean_pos {b:ℝ}(B:0<b)(m n:ℕ):0<clean b m n:=by
  unfold clean
  split_ifs with H
  · norm_num
  · unfold level
    by_cases M:m=0
    · have N:0<n:=by omega
      simp [M,div_pos (by positivity :0<(n:ℝ)) B]
    · have M0:0<m:=Nat.pos_of_ne_zero M
      positivity

def detCartan(b:ℝ)(M K:ℕ):ℝ:=
  ∏m∈range M,∏n∈range K,clean b m n*clean b (m+1) (n+1)/(clean b (m+1) n*clean b m (n+1))

theorem cartan_exact {b:ℝ}(B:0<b){M K:ℕ}(M0:0<M)(K0:0<K):
    detCartan b M K=(M*b+K/b)/(((M:ℝ)*b)*(K/b)):=by
  unfold detCartan
  rw [rectangle _ (fun m n ↦(clean_pos B m n).ne')]
  simp [clean,level,M0.ne',K0.ne']

theorem cartan_normalized {b:ℝ}(B:0<b){M K:ℕ}(M0:0<M)(K0:0<K):
    edge b M K*detCartan b M K=1:=by
  rw [cartan_exact B M0 K0]
  unfold edge
  have A:0<(M:ℝ)*b:=mul_pos (by positivity) B
  have C:0<(K:ℝ)/b:=div_pos (by positivity) B
  field_simp [A.ne',C.ne',(add_pos A C).ne']

def renPair(b z:ℝ)(M K:ℕ):ℝ:=edge b M K^2*detPair b z M K

theorem ren_eq {b z:ℝ}(B:0<b)(Z:z≠0){M K:ℕ}(M0:0<M)(K0:0<K):
    renPair b z M K=z^2*(1+z^2/(M*b+K/b)^2)/
      ((1+z^2/((M:ℝ)*b)^2)*(1+z^2/(K/b)^2)):=by
  have A:0<(M:ℝ)*b:=mul_pos (by positivity) B
  have C:0<(K:ℝ)/b:=div_pos (by positivity) B
  have D:0<(M*b+K/b)^2:=sq_pos_of_pos (add_pos A C)
  unfold renPair edge
  rw [exact_pair Z]
  field_simp [A.ne',C.ne',(add_pos A C).ne',show ((M:ℝ)*b)^2+z^2≠0 by positivity,
    show ((K:ℝ)/b)^2+z^2≠0 by positivity] <;>ring

def invRank(z:ℝ)(n:ℕ):ℝ:=z/(n+1:ℕ)
theorem scale_eq {b z:ℝ}(B:0<b)(Z:z≠0)(n:ℕ):
    renPair b z (n+1) (n+1)=z^2*(1+invRank z n^2/(b+1/b)^2)/
      ((1+invRank z n^2/b^2)*(1+invRank z n^2/(1/b)^2)):=by
  rw [ren_eq B Z (Nat.succ_pos _) (Nat.succ_pos _)]
  have P:0<((n+1:ℕ):ℝ):=by positivity
  have C:0<b+1/b:=add_pos B (by positivity)
  unfold invRank
  field_simp [P.ne',B.ne',C.ne',show (1/b:ℝ)≠0 by positivity] <;>ring

theorem root_limit {b z:ℝ}(B:0<b)(Z:z≠0):
    Tendsto (fun n:ℕ ↦renPair b z (n+1) (n+1)) atTop (𝓝 (z^2)):=by
  have R:Tendsto (fun n:ℕ ↦(n+1:ℕ)) atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n H
    omega
  have H:Tendsto (invRank z) atTop (𝓝 0):=by
    have T:= (tendsto_one_div_atTop_nhds_zero_nat.comp R).const_mul z
    unfold invRank
    simpa [div_eq_mul_inv] using T
  have W:ContinuousAt (fun t:ℝ ↦z^2*(1+t^2/(b+1/b)^2)/
      ((1+t^2/b^2)*(1+t^2/(1/b)^2))) 0:=by fun_prop (disch := norm_num)
  have T:=W.tendsto.comp H
  simp only [zero_pow (by decide :2≠0),zero_div,add_zero,mul_one,div_one] at T
  apply T.congr'
  filter_upwards with n
  exact (scale_eq B Z n).symm

#print axioms cartan_normalized
#print axioms root_limit
end AdS5CFT4.Localization.EllipsoidRenormalizedModes
