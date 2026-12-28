import AdS5CFT4.Localization.RectangleBorelMeasured
/-! # Actual absolute convergence of the conditional rectangle sector sum
At fixed positive inverse coupling, the Borel density has a
uniform bound for all positive divisor ratios. Thus the original
all-charge Gaussian Fourier amplitudes form an absolutely
convergent pair sum even before a possible Fourier reconstruction.
This still does not justify the conjectural full Young enumeration.
-/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open InstantonRectangle

theorem a_nonneg(p q:ℝ)(P:0 < p)(Q:0 < q):0 ≤ a p q:=by unfold a;positivity
theorem a_le(p q:ℝ)(P:0 < p)(Q:0 < q):a p q≤1/4:=by
  unfold a
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (p-q)]

theorem R_uniform(a u:ℝ)(A0:0 ≤ a)(A1:a≤1/4):|R a u| ≤300:=by
  have D:=den_pos u
  have D1:1≤den u:=by unfold den;linarith [sq_nonneg u]
  have U:u^2≤den u:=by unfold den;linarith
  have A2:a^2≤1/16:=by nlinarith [mul_le_mul_of_nonneg_left A1 A0]
  have C1:|9-27*a| ≤20:=abs_le.mpr ⟨by linarith,by linarith⟩
  have C2:|-240*a^2+195*a-30| ≤100:=abs_le.mpr ⟨by nlinarith [sq_nonneg a],by nlinarith [sq_nonneg a]⟩
  have C3:|480*a^2-153*a+9| ≤90:=abs_le.mpr ⟨by nlinarith [sq_nonneg a],by nlinarith [sq_nonneg a]⟩
  have C4:|-48*a^2+9*a| ≤10:=abs_le.mpr ⟨by nlinarith [sq_nonneg a],by nlinarith [sq_nonneg a]⟩
  have F1:|u|^6≤den u^5:=by
    rw [show (6:ℕ)=2*3 by decide,pow_mul,sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) U 3).trans (pow_le_pow_right₀ D1 (by decide))
  have F2:|u|^4≤den u^5:=by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) U 2).trans (pow_le_pow_right₀ D1 (by decide))
  have F3:|u|^2≤den u^5:=by rw [sq_abs];exact U.trans (by simpa using pow_le_pow_right₀ D1 (by decide:1≤5))
  have F0:(1:ℝ)≤den u^5:=one_le_pow₀ D1
  unfold R
  rw [abs_div,abs_of_pos (pow_pos D _),div_le_iff₀ (pow_pos D _)]
  let x:= (9-27*a)*u^6
  let y:=(-240*a^2+195*a-30)*u^4
  let z:=(480*a^2-153*a+9)*u^2
  let w:= -48*a^2+9*a
  have E:|x+y+z+w| ≤|x|+|y|+|z|+|w|:=by
    have H1:=abs_add_le (x+y+z) w
    have H2:=abs_add_le (x+y) z
    have H3:=abs_add_le x y
    linarith
  rw [show x+y+z-48*a^2+9*a=x+y+z+w by unfold w;ring]
  change |x+y+z+w| ≤_
  calc
    _≤|x|+|y|+|z|+|w|:=E
    _≤20*den u^5+100*den u^5+90*den u^5+10*den u^5:=by
      unfold x y z w
      simp only [abs_mul,abs_pow]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul C1 F1 (pow_nonneg (abs_nonneg _) _) (by norm_num))
        (mul_le_mul C2 F2 (pow_nonneg (abs_nonneg _) _) (by norm_num)))
        (mul_le_mul C3 F3 (pow_nonneg (abs_nonneg _) _) (by norm_num)))
        (C4.trans (by nlinarith only [F0]))
    _≤_:=by nlinarith only [pow_nonneg D.le 5]

theorem amplitude_uniform(p q Y:ℝ)(P:0 < p)(Q:0 < q)(Y0:0 < Y):
    |amplitude p q Y| ≤300/(p+q):=by
  have X0:0 < X p q Y:=by unfold X;positivity
  have S:0 < p+q:=by positivity
  have F:0 ≤ pref Y:=by unfold pref;positivity
  rw [amplitude_borel p q Y P Q Y0,abs_mul,abs_of_nonneg F]
  have H:|∫u:ℝ,e (X p q Y) u*R (a p q) u| ≤300*sqrt (π/(X p q Y)):=by
    apply (abs_integral_le_integral_abs).trans
    calc
      _≤∫u:ℝ,300*e (X p q Y) u:=by
        apply integral_mono (R_int (a p q) X0).abs ((integrable_exp_neg_mul_sq X0).const_mul _)
        intro u
        change |e (X p q Y) u*R (a p q) u| ≤300*e (X p q Y) u
        rw [abs_mul,abs_of_pos (show 0 < e (X p q Y) u from exp_pos _)]
        calc _≤e (X p q Y) u*300:=mul_le_mul_of_nonneg_left
                    (R_uniform _ _ (a_nonneg p q P Q) (a_le p q P Q)) (exp_pos _).le
             _=_:=by ring
      _=_:=by unfold e;rw [integral_const_mul,integral_gaussian]
  calc
    _≤pref Y*(300*sqrt (π/(X p q Y))):=mul_le_mul_of_nonneg_left H F
    _=_:=by
      unfold pref X
      rw [sqrt_div pi_pos.le,sqrt_mul (sq_nonneg _),sqrt_sq S.le]
      field_simp [(sqrt_pos.2 Y0).ne',(sqrt_pos.2 pi_pos).ne',S.ne'] <;>ring

def pairAmp(Y:ℝ)(a:ℕ×ℕ):ℝ:=
    exp (-2*(a.1+1:ℝ)*(a.2+1)*Y)*amplitude (a.1+1) (a.2+1) Y

theorem pairAmp_bound{Y:ℝ}(Y0:0 < Y)(a:ℕ×ℕ):
    |pairAmp Y a| ≤150*exp (-2*Y)*exp (-2*Y)^(a.1)*exp (-2*Y)^(a.2):=by
  let p:ℝ:=a.1+1
  let q:ℝ:=a.2+1
  have P:0 < p:=by unfold p;positivity
  have Q:0 < q:=by unfold q;positivity
  have S:2≤p+q:=by unfold p q;linarith [Nat.cast_nonneg (α:=ℝ) a.1,Nat.cast_nonneg (α:=ℝ) a.2]
  have A:p*q≥p+q-1:=by unfold p q;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.1) (Nat.cast_nonneg (α:=ℝ) a.2)]
  unfold pairAmp
  rw [abs_mul,abs_of_pos (exp_pos _)]
  change exp (-2*p*q*Y)* |amplitude p q Y| ≤_
  calc
    _≤exp (-2*p*q*Y)*(300/(p+q)):=mul_le_mul_of_nonneg_left (amplitude_uniform p q Y P Q Y0) (exp_pos _).le
    _≤exp (-2*p*q*Y)*150:=by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply (div_le_iff₀ (by positivity)).2
      linarith
    _≤exp (-2*Y*(p+q-1))*150:=by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      rw [exp_le_exp];nlinarith only [mul_le_mul_of_nonneg_left A Y0.le]
    _=_:=by
      unfold p q
      rw [←exp_nat_mul,←exp_nat_mul,←mul_assoc,←mul_assoc,show -2*Y*((a.1:ℝ)+1+((a.2:ℝ)+1)-1)=-2*Y+((a.1:ℝ)*(-2*Y)+(a.2:ℝ)*(-2*Y)) by ring,
        exp_add,exp_add]
      ring

theorem absolute_pair_sum{Y:ℝ}(Y0:0 < Y):Summable (fun a:ℕ×ℕ↦|pairAmp Y a|):=by
  let r:=exp (-2*Y)
  have R0:0 < r:=exp_pos _
  have R1:r<1:=by unfold r;rw [←exp_zero,exp_lt_exp];linarith
  have S:=summable_geometric_of_lt_one R0.le R1
  let f:=fun a:ℕ×ℕ↦150*r*r^a.1*r^a.2
  have H:Summable f:=by
    apply (summable_prod_of_nonneg (fun a↦by unfold f;positivity)).2
    constructor
    · intro j
      change Summable (fun k:ℕ↦(150*r*r^j)*r^k)
      exact S.mul_left _
    · change Summable (fun j:ℕ↦∑'k,(150*r*r^j)*r^k)
      simp_rw [tsum_mul_left]
      exact ((S.mul_left (150*r)).mul_right (∑'k:ℕ,r^k))
  apply H.of_nonneg_of_le (fun _↦abs_nonneg _)
  exact pairAmp_bound Y0
#print axioms amplitude_uniform
#print axioms absolute_pair_sum
end AdS5CFT4.Localization.RectangleBorel
