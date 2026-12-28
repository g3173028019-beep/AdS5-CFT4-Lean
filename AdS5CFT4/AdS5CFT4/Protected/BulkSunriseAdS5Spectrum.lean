import AdS5CFT4.Protected.BulkBubbleAdS5Spectrum
noncomputable section
namespace AdS5CFT4.Protected.BulkSunrise
open Real Filter Finset
open AdS5CFT4.Protected.BulkBubbleAdS5 (green numer)
open scoped Topology
def b(n:ℕ):ℝ:=((n:ℝ)+1)*(n+2)*(n+3)*(n+5)*(n+7)*(4*(n:ℝ)^2+68*n+243)/(840*(2*(n:ℝ)+9)*(2*n+11))
def beta(n:ℕ):ℝ:=b n/π^4
def dim(n:ℕ):ℝ:=12+2*(n:ℝ)
def top(n:ℕ):ℝ:=(2*(n:ℝ)+11)*b n
def bot(n:ℕ):ℝ:=(2*(n:ℝ)+9)*b n
def coef(n:ℕ):ℝ:=((n:ℝ)+1)*(n+2)*(2*(n:ℝ)^3+39*(n:ℝ)^2+229*n+405)/120
lemma beta_pos(n:ℕ):0<beta n:=by unfold beta b;positivity
lemma first_row:top 0=coef 0:=by norm_num [top,b,coef]
lemma next_row(n:ℕ):top (n+1)-coef (n+1)=bot n:=by
 have H:0≤(n:ℝ):=Nat.cast_nonneg n
 unfold top coef bot b;push_cast
 field_simp [show 2*(n:ℝ)+11≠0 by positivity,show 2*(n:ℝ)+13≠0 by positivity,show 2*(n:ℝ)+9≠0 by positivity] <;>ring
lemma choose_read(n k:ℕ):((n+k).choose k:ℝ)=((n+1).ascFactorial k:ℝ)/(k.factorial:ℝ):=by
 apply (eq_div_iff (by positivity: (k.factorial:ℝ)≠0)).2
 have H:((n+1).ascFactorial k:ℝ)=(k.factorial:ℝ)*((n+k).choose k:ℝ):=by exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose n k
 rw [H,mul_comm]
lemma coeff_choose(n:ℕ):coef n=(1/4)*((n+2).choose 2:ℝ)+(3/2)*((n+3).choose 3:ℝ)+3*((n+4).choose 4:ℝ)+2*((n+5).choose 5:ℝ):=by
 rw [choose_read n 2,choose_read n 3,choose_read n 4,choose_read n 5]
 unfold coef
 norm_num [Nat.ascFactorial_succ];push_cast;ring
lemma coeff_sum(q:ℝ)(Q:0<q)(Q1:q<1):HasSum (fun n:ℕ=>coef n*q^n) ((3-q)^3/(4*(1-q)^6)):=by
 have H:‖q‖<1:=by rwa [Real.norm_eq_abs,abs_of_pos Q]
 have T:=((((hasSum_choose_mul_geometric_of_norm_lt_one 2 H).mul_left (1/4:ℝ)).add ((hasSum_choose_mul_geometric_of_norm_lt_one 3 H).mul_left (3/2:ℝ))).add ((hasSum_choose_mul_geometric_of_norm_lt_one 4 H).mul_left (3:ℝ))).add ((hasSum_choose_mul_geometric_of_norm_lt_one 5 H).mul_left (2:ℝ))
 convert T using 1
 · funext n;rw [coeff_choose];ring
 · field_simp [show 1-q≠0 by linarith];ring
lemma bot_bound(n:ℕ):0≤bot n∧bot n≤5*((n:ℝ)+7)^7:=by
 let P:ℝ:=((n:ℝ)+1)*(n+2)*(n+3)*(n+5)*(n+7)*(4*(n:ℝ)^2+68*n+243)
 have H:0≤(n:ℝ):=Nat.cast_nonneg n
 have E:bot n=P/(840*(2*(n:ℝ)+11)):=by unfold bot b P;field_simp [show 2*(n:ℝ)+9≠0 by positivity,show 2*(n:ℝ)+11≠0 by positivity]<;>ring
 rw [E]
 have A:0≤P:=by unfold P;positivity
 refine ⟨by positivity,?_⟩
 calc
  _≤P:= (div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right A (by linarith))
  _≤((n:ℝ)+7)*((n:ℝ)+7)*((n:ℝ)+7)*((n:ℝ)+7)*((n:ℝ)+7)*(5*((n:ℝ)+7)^2):=by unfold P;gcongr <;> nlinarith
  _=_:=by ring
lemma bot_summable(q:ℝ)(Q:0<q)(Q1:q<1):Summable (fun n:ℕ=>bot n*q^n):=by
 have A:=summable_pow_mul_geometric_of_norm_lt_one 7 (show ‖q‖<1 by rwa [Real.norm_eq_abs,abs_of_pos Q])
 have C:Summable (fun n:ℕ=>((n:ℝ)+7)^7*q^n):=by
   convert ((summable_nat_add_iff 7).mpr A).mul_right ((q^7)⁻¹) using 1
   funext n;push_cast;rw [pow_add];field_simp [Q.ne']<;>ring
 apply (C.mul_left 5).of_nonneg_of_le
 · intro n;exact mul_nonneg (bot_bound n).1 (pow_nonneg Q.le n)
 · intro n;have H:=mul_le_mul_of_nonneg_right (bot_bound n).2 (pow_nonneg Q.le n);simpa [mul_assoc] using H

theorem actual_rows(q:ℝ)(Q:0<q)(Q1:q<1):HasSum (fun n:ℕ=>top n*q^n-bot n*q^(n+1)) ((3-q)^3/(4*(1-q)^6)):=by
 let F:ℕ→ℝ:=fun n=>(top n-coef n)*q^n
 let T:ℕ→ℝ:=fun n=>bot n*q^(n+1)
 have TS:Summable T:=by convert (bot_summable q Q Q1).mul_right q using 1;funext n;unfold T;rw [pow_succ];ring
 have FT:HasSum (fun n:ℕ=>F (n+1)) (∑' n,T n):=by convert TS.hasSum using 1;funext n;unfold F T;rw [next_row]
 have F0:F 0=0:=by simp [F,first_row]
 have FS:HasSum F (∑' n,T n):=by have E:=(hasSum_nat_add_iff (f:=F) 1).mp FT;simpa [F0] using E
 convert ((FS.sub TS.hasSum).add (coeff_sum q Q Q1)) using 1
 · funext n;unfold F T;ring
 · ring
theorem actual_sunrise(r:ℝ)(R:0<r)(R1:r<1):HasSum (fun n:ℕ=>beta n*green (dim n) r) ((green 4 r)^3):=by
 have Q:r^2<1:=by nlinarith [mul_pos R (sub_pos.mpr R1)]
 have D:1-r^2≠0:=by linarith
 have H:=(actual_rows (r^2) (by positivity) Q).mul_left (r^12/(2*π^6*(1-r^2)^3))
 convert H using 1
 · funext n
   have E:r^(dim n)=r^12*(r^2)^n:=by unfold dim;rw [show 12+2*(n:ℝ)=(12:ℝ)+((2*n:ℕ):ℝ) by push_cast;ring,Real.rpow_add R,show r^(12:ℝ)=r^12 by exact Real.rpow_natCast r 12,Real.rpow_natCast,pow_mul]
   unfold beta green numer top bot;rw [E,pow_succ];unfold dim
   field_simp [D,pi_ne_zero]<;>ring
 · unfold green numer
   rw [show r^(4:ℝ)=r^4 by exact Real.rpow_natCast r 4]
   field_simp [D,pi_ne_zero]<;>ring
#print axioms next_row
#print axioms coeff_sum
#print axioms actual_rows
#print axioms actual_sunrise
end AdS5CFT4.Protected.BulkSunrise
