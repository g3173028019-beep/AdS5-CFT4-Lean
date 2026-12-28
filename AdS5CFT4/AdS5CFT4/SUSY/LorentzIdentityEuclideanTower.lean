import AdS5CFT4.SUSY.LorentzIdentityEuclideanRows
import AdS5CFT4.SUSY.LorentzInversionExtension

/-! Promote the independently measured finite positive
coefficient rows to an actually converging Euclidean
even-spin collinear tower, then compare the OPE weights
to the independent Lorentzian-inversion Gamma readout.
The factor of 2 is the two identical crossed identity
channels for even physical spin ℓ=2i. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion.Euclidean
open Real Finset PositiveBlock FreeCurrents
open TwistFour

def index(i:ℕ):ℕ:=2*i+1
def wcoeff(i:ℕ):ℝ:=(2*i+1:ℝ)*(2*i+2)*weight (index i)
def terms(z:ℝ)(n i:ℕ):ℝ:=z^n*weightedBand n i

lemma weighted_entry(i j:ℕ):
 weightedBand (index i+j) i=wcoeff i*coeff (height (index i)) j:=by
 unfold weightedBand oddBand wcoeff index height
 rw [if_pos (by omega),Nat.add_sub_cancel_left,←FreeCurrents.entry];ring

lemma term_pos{z:ℝ}(hz:0≤z)(n i:ℕ):0≤terms z n i:=by
 unfold terms weightedBand oddBand
 split_ifs
 · unfold FreeCurrents.val
   positivity [Bpos (2*i+1) (n-(2*i+1))]
 · positivity

theorem column(i:ℕ){z:ℝ}(hz:0≤z)(h1:z<1):
 HasSum (fun n=>terms z n i) (wcoeff i*z^(index i)*series (height (index i)) z):=by
 have H:=(real_sum (height_pos (index i)) hz h1).mul_left (wcoeff i*z^(index i))
 have Z:∑n∈range (index i),terms z n i=0:=by
  apply sum_eq_zero
  intro n hn
  have t:=mem_range.mp hn
  unfold index at t
  simp [terms,weightedBand,oddBand,show ¬2*i+1≤n by omega]
 rw [←hasSum_nat_add_iff' (index i),Z,sub_zero]
 apply H.congr_fun
 intro j
 unfold terms
 rw [show j+index i=index i+j by omega,pow_add,weighted_entry]
 ring

theorem finite_row(z:ℝ)(n:ℕ):HasSum (terms z n) (z^n*rowValue n):=by
 rw [←weighted_row n,mul_sum]
 apply hasSum_sum_of_ne_finset_zero
 intro i h
 rw [mem_range] at h
 simp [terms,weightedBand,oddBand,show ¬2*i+1≤n by omega]

lemma nat_mul_series{z:ℝ}(hz:0≤z)(h1:z<1):
 HasSum (fun n:ℕ=>(n:ℝ)*z^n) (z/(1-z)^2):=by
 rw [←hasSum_nat_add_iff' 1,sum_range_one]
 simp only [Nat.cast_zero,zero_mul,sub_zero]
 have X:‖z‖<1:=by rw [Real.norm_eq_abs,abs_of_nonneg hz];exact h1
 have H:=(hasSum_choose_mul_geometric_of_norm_lt_one 1 X).mul_left z
 have E:z*(1/(1-z)^(1+1))=z/(1-z)^2:=by ring
 rw [E] at H
 apply H.congr_fun
 intro n
 simp [Nat.choose_one_right,pow_succ]
 ring

lemma singleton_series(z:ℝ):HasSum (fun n:ℕ=>if n=1 then z else 0) z:=by
 have H:HasSum (fun n:ℕ=>if n=1 then z else 0)
  (∑i∈({1}:Finset ℕ),if i=1 then z else 0):=by
  apply hasSum_sum_of_ne_finset_zero
  intro n h
  simp_all
 simpa using H

theorem total{z:ℝ}(hz:0≤z)(h1:z<1):
 HasSum (fun n:ℕ=>z^n*rowValue n) (z/(1-z)^2+z):=by
 have H:=(nat_mul_series hz h1).add (singleton_series z)
 apply H.congr_fun
 intro n
 unfold rowValue
 by_cases h:n=1 <;>simp [h] <;>ring

theorem actual_tower{z:ℝ}(hz:0≤z)(h1:z<1):
 HasSum (fun i:ℕ=>wcoeff i*realSeed (height (index i)) z)
  (z^2+(z/(1-z))^2):=by
 have J:Summable (Function.uncurry (terms z)):=by
  apply (summable_prod_of_nonneg (fun v=>term_pos hz v.1 v.2)).mpr
  refine ⟨fun n=>(finite_row z n).summable,?_⟩
  simp only [(finite_row z _).tsum_eq];exact (total hz h1).summable
 have E:=J.tsum_comm
 simp only [(finite_row z _).tsum_eq,(column _ hz h1).tsum_eq,(total hz h1).tsum_eq] at E
 have K:=(summable_prod_of_nonneg (f:=fun v:ℕ×ℕ=>terms z v.2 v.1)
  (fun v=>term_pos hz v.2 v.1)).mp J.prod_symm
 have S:=(E ▸ (K.2.congr (fun i=>(column i hz h1).tsum_eq)).hasSum).mul_left z
 rw [show z*(z/(1-z)^2+z)=z^2+(z/(1-z))^2 by field_simp [(sub_pos.mpr h1).ne'] <;>ring] at S
 apply S.congr_fun
 intro i
 unfold realSeed height
 rw [show (index i:ℝ)+1=((index i+1:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast,pow_succ]
 ring

lemma weight_gamma(k:ℕ)(hk:0<k):
 (k:ℝ)*(k+1)*weight k=2*closedCoef k 2:=by
 rw [closed_at_two k hk]
 unfold FreeCurrents.weight FreeCurrents.A TwistFour.fac
 have F:((Nat.factorial k:ℕ):ℝ)=(k:ℝ)*(Nat.factorial (k-1):ℝ):=by
  rw [←show k-1+1=k by omega,Nat.factorial_succ]
  push_cast
  rw [show ((k-1:ℕ):ℝ)+1=(k:ℝ) by exact_mod_cast (Nat.sub_add_cancel (by omega:1≤k))]
 rw [show 2*k+1=(2*k)+1 by omega,Nat.factorial_succ (2*k),Nat.factorial_succ k]
 push_cast
 field_simp [show (Nat.factorial k:ℝ)≠0 by positivity,
  show (Nat.factorial (2*k):ℝ)≠0 by positivity,show (Nat.factorial (k-1):ℝ)≠0 by positivity]
 rw [F] <;>ring

theorem inversion_weight_tower{z:ℝ}(hz:0≤z)(h1:z<1):
 HasSum (fun i:ℕ=>2*closedCoef (2*i+1) 2*realSeed (height (2*i+1)) z)
   (z^2+(z/(1-z))^2):=by
 apply (actual_tower hz h1).congr_fun
 intro i
 unfold wcoeff index
 have E:=weight_gamma (2*i+1) (by omega)
 push_cast at E
 rw [←E]
 ring

#print axioms actual_tower
#print axioms weight_gamma
#print axioms inversion_weight_tower
end AdS5CFT4.SUSY.LorentzInversion.Euclidean
