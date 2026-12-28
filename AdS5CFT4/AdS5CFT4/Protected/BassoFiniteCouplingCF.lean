import AdS5CFT4.Perturbative.BassoSlopeResponse
import AdS5CFT4.Localization.ChiralBesselRecurrence
noncomputable section
namespace AdS5CFT4.Protected.BassoCF
open Real Filter
open scoped Topology
open AdS5CFT4.Perturbative.Basso (slopeLambda slope_mean countMean thick_pos)
open AdS5CFT4.Localization.ChiralBesselRecurrence (recurrence)
open AdS5CFT4.Localization.WilsonChiralBessel (thick)

def a(j:ℕ):ℝ:=2*((j:ℝ)+1)
def f(j:ℕ)(l:ℝ):ℝ:=thick (j+1) (l/4)/(2*thick j (l/4))
def step(l:ℝ)(j:ℕ)(u:ℝ):ℝ:=1/(a j+l*u)
def cf(l:ℝ):ℕ→ℕ→ℝ
|0,_=>0
|m+1,j=>step l j (cf l m (j+1))
lemma apos(j:ℕ):0<a j:=by unfold a;positivity
lemma fpos(j:ℕ){l:ℝ}(h:0≤l):0<f j l:=by unfold f;positivity [thick_pos j (show 0≤l/4 by positivity),thick_pos (j+1) (show 0≤l/4 by positivity)]
theorem actual_step(j:ℕ){l:ℝ}(h:0≤l):f j l=step l j (f (j+1) l):=by
 have R:=recurrence j (show 0≤l/4 by positivity)
 have A:=thick_pos j (show 0≤l/4 by positivity)
 have B:=thick_pos (j+1) (show 0≤l/4 by positivity)
 have E:a j+l*f (j+1) l=2*thick j (l/4)/thick (j+1) (l/4):=by
  unfold a f;field_simp [B.ne'];first | linear_combination -2*R | linear_combination -4*R
 rw [step,E,f];field_simp [A.ne',B.ne']
lemma physical_read{j:ℕ}(hj:0<j){l:ℝ}(hl:0<l):slopeLambda j l=l*f j l/(j:ℝ):=by
 rw [slope_mean j hl];unfold countMean f;ring
lemma denpos(j:ℕ){l u:ℝ}(hl:0≤l)(hu:0≤u):0<a j+l*u:=add_pos_of_pos_of_nonneg (apos j) (mul_nonneg hl hu)
lemma cf_nonneg{l:ℝ}(hl:0≤l)(m j:ℕ):0≤cf l m j:=by
 induction m generalizing j with
 |zero=>simp [cf]
 |succ m ih=>exact (one_div_pos.mpr (denpos j hl (ih _))).le
lemma antitone_step(j:ℕ){l u v:ℝ}(hl:0≤l)(hu:0≤u)(h:u≤v):step l j v≤step l j u:=by
 unfold step;apply div_le_div_of_nonneg_left zero_le_one (denpos j hl hu);gcongr
lemma f_upper(j:ℕ){l:ℝ}(h:0≤l):f j l≤1/a j:=by
 rw [actual_step j h,step];apply div_le_div_of_nonneg_left zero_le_one (apos j);exact le_add_of_nonneg_right (mul_nonneg h (fpos (j+1) h).le)
theorem alternating{l:ℝ}(h:0≤l)(m j:ℕ):cf l (2*m) j≤f j l ∧ f j l≤cf l (2*m+1) j:=by
 induction m generalizing j with
 |zero=>simpa [cf,step] using And.intro (fpos j h).le (f_upper j h)
 |succ m ih=>
  have A(k:ℕ):cf l (2*(m+1)) k≤f k l:=by
   rw [show 2*(m+1)=(2*m+1)+1 by omega,cf,actual_step k h]
   exact antitone_step k h (fpos (k+1) h).le (ih (k+1)).2
  refine ⟨A j,?_⟩
  rw [cf,actual_step j h]
  exact antitone_step j h (cf_nonneg h _ _) (A (j+1))
lemma step_lip(j:ℕ){l u v:ℝ}(h:0≤l)(hu:0≤u)(hv:0≤v):
 |step l j u-step l j v|≤(l/(4*((j:ℝ)+1)))*|u-v|:=by
 have U:=denpos j h hu;have V:=denpos j h hv
 have E:step l j u-step l j v=l*(v-u)/((a j+l*u)*(a j+l*v)):=by unfold step;field_simp [U.ne',V.ne'];ring
 have M:a j*a j≤(a j+l*u)*(a j+l*v):=mul_le_mul (le_add_of_nonneg_right (mul_nonneg h hu)) (le_add_of_nonneg_right (mul_nonneg h hv)) (apos j).le U.le
 have P:4*((j:ℝ)+1)≤a j*a j:=by unfold a;nlinarith only [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
 rw [E,abs_div,abs_mul,abs_of_nonneg h,abs_of_pos (mul_pos U V),abs_sub_comm]
 calc _≤l*|u-v|/(4*((j:ℝ)+1)):=div_le_div_of_nonneg_left (mul_nonneg h (abs_nonneg _)) (by positivity) (P.trans M)
  _=_:=by ring
def error(l:ℝ)(m j:ℕ):ℝ:=1/2*(l/4)^m*((j.factorial:ℝ)/(j+m).factorial)
lemma error_step(l:ℝ)(m j:ℕ):l/(4*((j:ℝ)+1))*error l m (j+1)=error l (m+1) j:=by
 unfold error;rw [show j+(m+1)=j+1+m by omega,Nat.factorial_succ j,pow_succ];push_cast
 field_simp [show (j:ℝ)+1≠0 by positivity,show ((j+1+m).factorial:ℝ)≠0 by positivity] <;> ring
theorem certified_error{l:ℝ}(h:0≤l)(m j:ℕ):|cf l m j-f j l|≤error l m j:=by
 induction m generalizing j with
 |zero=>
  rw [cf,zero_sub,abs_neg,abs_of_nonneg (fpos j h).le,error,pow_zero,mul_one,Nat.add_zero,div_self (by positivity),mul_one]
  exact (f_upper j h).trans ((div_le_iff₀ (apos j)).2 (by unfold a;linarith [Nat.cast_nonneg (α:=ℝ) j]))
 |succ m ih=>
  rw [cf,actual_step j h,←error_step]
  exact (step_lip j h (cf_nonneg h m (j+1)) (fpos (j+1) h).le).trans (mul_le_mul_of_nonneg_left (ih _) (by positivity))
theorem compact_error{l R:ℝ}(hl:0≤l)(hR:l≤R)(m j:ℕ):
 |cf l m j-f j l|≤((j.factorial:ℝ)/2)*((R/4)^m/m.factorial):=by
 apply (certified_error hl m j).trans
 unfold error
 have D:(m.factorial:ℝ)≤(j+m).factorial:=by exact_mod_cast Nat.factorial_le (show m≤j+m by omega)
 have hR0:0≤R:=hl.trans hR
 calc _≤1/2*(R/4)^m*((j.factorial:ℝ)/m.factorial):=by gcongr <;> positivity
  _=_:=by ring
theorem actual_cf_limit{l:ℝ}(h:0≤l)(j:ℕ):Tendsto (fun m=>cf l m j) atTop (𝓝 (f j l)):=by
 apply tendsto_iff_norm_sub_tendsto_zero.2
 have T:=((Real.summable_pow_div_factorial (l/4)).tendsto_atTop_zero).const_mul ((j.factorial:ℝ)/2)
 simp only [mul_zero] at T
 apply squeeze_zero (fun _=>norm_nonneg _) (fun m=>by simpa [Real.norm_eq_abs] using compact_error h le_rfl m j) T
#print axioms actual_step
#print axioms physical_read
#print axioms certified_error
#print axioms actual_cf_limit
end AdS5CFT4.Protected.BassoCF
