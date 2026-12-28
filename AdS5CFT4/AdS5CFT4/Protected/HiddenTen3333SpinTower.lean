import AdS5CFT4.Protected.HiddenTen3333CasimirRow
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeSpin
open Real Finset MeasureTheory
open AdS5CFT4.Protected.HiddenTen.ThreeRow
open AdS5CFT4.SUSY.PositiveBlock
open scoped Classical
def common(l:ℕ):ℝ:=((l+4).factorial:ℝ)^2/((2*l+8).factorial:ℝ)
lemma common_pos(l:ℕ):0<common l:=by unfold common;positivity
def Brow(n i:ℕ):ℝ:=18*common (2*i)*colCoeff (2*i) n
/-- Historical exact finite 2233 measured row, MixedRow.sum_band 1,
col_entry, head_common and coefficient. Not assumed 3333. -/
def BaseTelescope:Prop:=∀n:ℕ,(∑i∈range (n+1),Brow n i)=base23 n
lemma brow_zero(n i:ℕ)(h:n<2*i):Brow n i=0:=by unfold Brow;rw [below _ _ h,mul_zero]
lemma prev_mul(a:ℝ)(f:ℕ→ℝ)(n:ℕ):previous (fun m=>a*f m) n=a*previous f n:=by by_cases H:n=0 <;>simp [previous,H]
lemma brow_transfer(n i:ℕ):cas n*Brow n i-((n:ℝ)+4)^2*previous (fun m=>Brow m i) n=cas (2*i)*Brow n i:=by
 unfold Brow;rw [prev_mul]
 linear_combination (18*common (2*i))*gauss_transfer (2*i) n
lemma prev_sum(H:BaseTelescope)(n:ℕ):(∑i∈range (n+1),previous (fun m=>Brow m i) n)=previous base23 n:=by
 cases n with
 | zero=>simp [previous]
 | succ m=>simp only [previous,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one];rw [Finset.sum_range_succ,brow_zero m (m+1) (by omega),add_zero,H]
def Wrow(n i:ℕ):ℝ:=cas (2*i)*Brow n i/12
def unitWeight(l:ℕ):ℝ:= -(3/2:ℝ)*cas l*common l
def block(l:ℕ)(z:ℝ):ℝ:=z^l*series ((l:ℝ)+5) z
lemma wrow_nonneg(n i:ℕ):0≤Wrow n i:=by
 unfold Wrow Brow cas
 positivity [common_pos (2*i),col_nonneg (2*i) n]
lemma wrow_zero(n i:ℕ)(h:n<2*i):Wrow n i=0:=by unfold Wrow;rw [brow_zero _ _ h,mul_zero,zero_div]
/-- Actual new weighted finite coefficient decomposition. -/
theorem weighted_row(H:BaseTelescope)(n:ℕ):(∑i∈range (n+1),Wrow n i)= -firstCoef n:=by
 calc _=∑i∈range (n+1),(cas n*Brow n i-((n:ℝ)+4)^2*previous (fun m=>Brow m i) n)/12:=by
           apply sum_congr rfl;intro i _;rw [brow_transfer,Wrow]
      _=(cas n*(∑i∈range (n+1),Brow n i)-((n:ℝ)+4)^2*(∑i∈range (n+1),previous (fun m=>Brow m i) n))/12:=by
           rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
      _=_:=by rw [H,prev_sum H,←actual_transfer];ring
def terms(z:ℝ)(n i:ℕ):ℝ:=z^n*Wrow n i
lemma terms_nonneg{z:ℝ}(Z:0≤z)(n i:ℕ):0≤terms z n i:=by unfold terms;positivity [wrow_nonneg n i]
lemma finite_row(H:BaseTelescope)(z:ℝ)(n:ℕ):HasSum (terms z n) (z^n*(-firstCoef n)):=by
 rw [←weighted_row H,mul_sum];apply hasSum_sum_of_ne_finset_zero
 intro i hi;rw [mem_range] at hi
 unfold terms;rw [wrow_zero n i (by omega),mul_zero]
lemma column(i:ℕ){z:ℝ}(Z:0≤z)(P:z<1):HasSum (fun n=>terms z n i) (-unitWeight (2*i)*block (2*i) z):=by
 have H:=(real_sum (h:=((2*i:ℕ):ℝ)+5) (by positivity) Z P).mul_left (-unitWeight (2*i)*z^(2*i))
 have E:∑j∈range (2*i),terms z j i=0:=by
   apply sum_eq_zero;intro j hj;rw [mem_range] at hj;unfold terms;rw [wrow_zero j i hj,mul_zero]
 rw [←hasSum_nat_add_iff' (2*i),E,sub_zero];unfold block;rw [←mul_assoc]
 apply H.congr_fun;intro j
 unfold terms Wrow Brow colCoeff unitWeight
 rw [if_pos (by omega),show j+2*i-2*i=j by omega,pow_add]
 ring
/-- Actual all-even-spin 3333 leading logarithmic row, measured Euler
profile and nonnegative Fubini. -/
theorem actual_all_spin_3333(H:BaseTelescope){z:ℝ}(Z:0≤z)(P:z<1):HasSum (fun i:ℕ=>unitWeight (2*i)*block (2*i) z) (fullFirst (1-z)).re:=by
 have R:HasSum (fun n=>z^n*(-firstCoef n)) (-(fullFirst (1-z)).re):=by
   apply (actual_first_series Z P).neg.congr_fun;intro n;ring
 have J:Summable (Function.uncurry (terms z)):=by
   apply (summable_prod_of_nonneg (fun p=>terms_nonneg Z p.1 p.2)).mpr
   refine ⟨fun n=>(finite_row H z n).summable,?_⟩
   simpa only [(finite_row H z _).tsum_eq] using R.summable
 have E:=J.tsum_comm
 simp only [(finite_row H z _).tsum_eq,(column _ Z P).tsum_eq,R.tsum_eq] at E
 have K:=(summable_prod_of_nonneg (f:=fun p:ℕ×ℕ=>terms z p.2 p.1) (fun p=>terms_nonneg Z p.2 p.1)).mp J.prod_symm
 have V:HasSum (fun i=> -unitWeight (2*i)*block (2*i) z) (-(fullFirst (1-z)).re):=E ▸ (K.2.congr (fun i=>(column i Z P).tsum_eq)).hasSum
 have N:=V.neg;rw [neg_neg] at N;apply N.congr_fun;intro i;ring
theorem actual_m33(l:ℕ):36*unitWeight l=common l*(-54*cas l):=by unfold unitWeight;ring
theorem independent_spin_two:firstCoef 2-firstCoef 0*coeff 5 2=unitWeight 2 ∧ unitWeight 2= -3/28:=by
 rw [first_three_coefficients.1,first_three_coefficients.2.2]
 norm_num [coeff,step,unitWeight,cas,common,Nat.factorial]
theorem actual_spin2_pencil(t:ℝ):(-96-12*t)*(36*unitWeight 2/common 2-243*t)-432^2=12*243*(t+20)*(t+8/3):=by
 rw [actual_m33];norm_num [cas,common,Nat.factorial] <;>ring
#print axioms weighted_row
#print axioms actual_all_spin_3333
#print axioms independent_spin_two
#print axioms actual_spin2_pencil
end AdS5CFT4.Protected.HiddenTen.ThreeSpin
