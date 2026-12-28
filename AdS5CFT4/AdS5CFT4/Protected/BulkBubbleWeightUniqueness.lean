import AdS5CFT4.Protected.BulkBubbleAdS5Spectrum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace AdS5CFT4.Protected.BulkBubbleAdS5
open Real Filter Finset
open scoped Topology

def energyDim (D:ℝ)(n:ℕ):ℝ:=D+2*n
def signedRow (D:ℝ)(w:ℕ→ℝ)(q:ℝ)(n:ℕ):ℝ:=w n*numer (energyDim D n) q*q^n
def tailRow (D:ℝ)(w:ℕ→ℝ)(m:ℕ)(q:ℝ)(k:ℕ):ℝ:=w (k+m)*numer (energyDim D (k+m)) q*q^k

lemma dim_bound {D:ℝ}(H:4≤D)(n:ℕ):4≤energyDim D n:=by unfold energyDim;linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma numer_range {D q:ℝ}(H:4≤D)(Q:0≤q)(Q1:q≤1/2):
 0≤numer D q ∧ numer D q≤D-1 ∧ D-1≤2*numer D q:=by
 have A:=mul_nonneg (show 0≤D-3 by linarith) Q
 have B:=mul_le_mul_of_nonneg_left Q1 (show 0≤D-3 by linarith)
 unfold numer;constructor <;>try constructor <;>linarith

lemma weighted_summable (D:ℝ)(w:ℕ→ℝ)(H:4≤D)(A:Summable (signedRow D w (1/2))):
 Summable (fun n=> |w n| *(energyDim D n-1)*(1/2:ℝ)^n):=by
 apply (A.norm.mul_left 2).of_nonneg_of_le (fun n=>mul_nonneg (mul_nonneg (abs_nonneg _) (by have J:=dim_bound H n;linarith)) (by positivity))
 intro n
 obtain ⟨N,U,V⟩:=numer_range (dim_bound H n) (by norm_num:0≤(1/2:ℝ)) le_rfl
 simp only [signedRow,Real.norm_eq_abs,abs_mul,abs_of_nonneg N,abs_of_nonneg (show 0≤(1/2:ℝ)^n by positivity)]
 calc _≤ |w n| *(2*numer (energyDim D n) (1/2))*(1/2:ℝ)^n:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left V (abs_nonneg _)) (by positivity)
      _=_:=by ring

lemma tail_weighted (D:ℝ)(w:ℕ→ℝ)(m:ℕ)(A:Summable (fun n=> |w n| *(energyDim D n-1)*(1/2:ℝ)^n)):
 Summable (fun k=> |w (k+m)| *(energyDim D (k+m)-1)*(1/2:ℝ)^k):=by
 have T:=((summable_nat_add_iff m).mpr A).mul_left ((2:ℝ)^m)
 convert T using 1
 funext k
 rw [pow_add (1/2:ℝ) k m]
 have E:(2:ℝ)^m*(1/2:ℝ)^m=1:=by rw [←mul_pow];norm_num
 calc _= |w (k+m)| *(energyDim D (k+m)-1)*(1/2:ℝ)^k*((2:ℝ)^m*(1/2:ℝ)^m):=by rw [E,mul_one]
      _=_:=by ring

lemma tail_limit (D:ℝ)(w:ℕ→ℝ)(m:ℕ)(H:4≤D)
 (A:Summable (fun n=> |w n| *(energyDim D n-1)*(1/2:ℝ)^n)):
 Tendsto (fun q:ℝ=>∑'k,tailRow D w m q k) (𝓝[>] 0) (𝓝 (w m*(energyDim D m-1))):=by
 have S:(∑'k,tailRow D w m 0 k)=w m*(energyDim D m-1):=by
  rw [tsum_eq_single 0 (fun k hk=>by simp [tailRow,zero_pow hk])]
  simp [tailRow,numer]
 rw [←S]
 apply tendsto_tsum_of_dominated_convergence (tail_weighted D w m A)
 · intro k
   have C:Continuous (fun q:ℝ=>tailRow D w m q k):=by unfold tailRow numer;fun_prop
   exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num:0<(1/2:ℝ)))] with q Q U k
   change 0<q at Q
   obtain ⟨A,B,C⟩:=numer_range (dim_bound H (k+m)) Q.le U.le
   rw [tailRow,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg A,abs_of_nonneg (pow_nonneg Q.le _)]
   exact mul_le_mul (mul_le_mul_of_nonneg_left B (abs_nonneg _)) (pow_le_pow_left₀ Q.le U.le k) (pow_nonneg Q.le _) (mul_nonneg (abs_nonneg _) (by have J:=dim_bound H (k+m);linarith))

/-- An actually summable signed tower with zero separated response has every residue zero. -/
theorem signed_unique (D:ℝ)(w:ℕ→ℝ)(H:4≤D)
 (S:∀q:ℝ,0 < q → q ≤ 1/2 → HasSum (signedRow D w q) 0):∀n,w n=0:=by
 have A:=weighted_summable D w H (S (1/2) (by norm_num) le_rfl).summable
 intro m
 induction m using Nat.strong_induction_on with
 | ind m IH=>
   have L:=tail_limit D w m H A
   have Z:Tendsto (fun q:ℝ=>∑'k,tailRow D w m q k) (𝓝[>] 0) (𝓝 (0:ℝ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num:0<(1/2:ℝ)))] with q Q U
    change 0<q at Q
    have J:(∑n∈range m,signedRow D w q n)=0:=by
     apply sum_eq_zero;intro n hn
     simp [signedRow,IH n (mem_range.mp hn)]
    have T:HasSum (fun k=>signedRow D w q (k+m)) 0:=by simpa [J] using (hasSum_nat_add_iff' m).mpr (S q Q U.le)
    have M:HasSum (tailRow D w m q) 0:=by
     have T':HasSum (fun k=>signedRow D w q (k+m)/(q^m)) 0:=by simpa only [zero_div] using T.div_const (q^m)
     apply T'.congr_fun
     intro k
     unfold signedRow tailRow
     rw [pow_add]
     field_simp [(pow_pos Q m).ne'] <;>ring
    exact M.tsum_eq.symm
   have E:w m*(energyDim D m-1)=0:=tendsto_nhds_unique L Z
   exact (mul_eq_zero.mp E).resolve_right (by have J:=dim_bound H m;linarith)

lemma scale_kernel (D r:ℝ)(n:ℕ)(hr:0<r)(h1:r<1):
 (2*Real.pi^2*(1-r^2)^3/r^D)*green (energyDim D n) r=numer (energyDim D n) (r^2)*(r^2)^n:=by
 have J:1-r^2≠0:=by nlinarith [mul_pos hr (sub_pos.mpr h1)]
 have R:r^(energyDim D n)=r^D*(r^2)^n:=by
  unfold energyDim
  rw [Real.rpow_add hr,show (2*(n:ℝ))=((2*n:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,pow_mul]
 unfold green
 rw [R]
 field_simp [J,Real.pi_ne_zero,(Real.rpow_pos_of_pos hr D).ne'] <;>ring

theorem actual_weight_unique (a b:ℝ)(ha:2≤a)(hb:2≤b)(W:ℕ→ℝ)
 (S:∀r:ℝ,0 < r → r < 1 → HasSum (fun n=>W n*green (energyDim (a+b) n) r) (green a r*green b r)):
 ∀n,W n=weight a b n:=by
 let w:ℕ→ℝ:=fun n=>W n-weight a b n
 have A:∀q:ℝ,0 < q → q ≤ 1/2 → HasSum (signedRow (a+b) w q) 0:=by
  intro q Q U
  let r:=Real.sqrt q
  have R:0<r:=Real.sqrt_pos.2 Q
  have R2:r^2=q:=Real.sq_sqrt Q.le
  have R1:r<1:=by nlinarith
  have B:HasSum (fun n=>weight a b n*green (energyDim (a+b) n) r) (green a r*green b r):=actual_product a b r ha hb R R1
  have T:=((S r R R1).sub B).mul_left (2*Real.pi^2*(1-r^2)^3/r^(a+b))
  rw [sub_self,mul_zero] at T
  apply T.congr_fun
  intro n
  symm
  calc
   _=(W n-weight a b n)*((2*Real.pi^2*(1-r^2)^3/r^(a+b))*green (energyDim (a+b) n) r):=by ring
   _=_:=by rw [scale_kernel _ _ _ R R1,R2,signedRow];dsimp [w];ring
 intro n
 exact sub_eq_zero.mp (signed_unique (a+b) w (by linarith) A n)

#print axioms tail_limit
#print axioms signed_unique
#print axioms actual_weight_unique
end AdS5CFT4.Protected.BulkBubbleAdS5
