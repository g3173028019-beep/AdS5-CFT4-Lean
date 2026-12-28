import AdS5CFT4.Perturbative.BETHEFiniteGPhase
import Mathlib.Algebra.Order.Ring.Abs

/-! Direct finite-coupling Lipschitz control of the physical spectral
charges from their literal radical and trigonometric formula. This
does not require elaborating a derivative of the infinite phase. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MagnonRep
set_option backward.isDefEq.respectTransparency false

theorem half_sin_diff (p q:ℝ):|Real.sin (p/2)-Real.sin (q/2)|≤|p-q|/2:=by
  simpa only [←sub_div,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] using abs_sin_sub_sin_le (p/2) (q/2)

theorem energy_diff(g p q:ℝ):|energy g p-energy g q|≤8*g^2*|p-q|:=by
  have E(x:ℝ):energy g x^2=1+16*g^2*Real.sin (x/2)^2:=by
    unfold energy
    exact Real.sq_sqrt (by positivity)
  have P:2≤energy g p+energy g q:=by linarith [energy_ge_one g p,energy_ge_one g q]
  have Q:0<energy g p+energy g q:=by linarith
  have T:((energy g p-energy g q)*(energy g p+energy g q))=
      16*g^2*((Real.sin (p/2)-Real.sin (q/2))*(Real.sin (p/2)+Real.sin (q/2))):=by
    linear_combination E p-E q
  have D:=congrArg abs T
  rw [abs_mul,abs_of_pos Q,abs_mul,abs_of_nonneg (by positivity:0≤16*g^2),abs_mul] at D
  have S:|Real.sin (p/2)+Real.sin (q/2)|≤2:=(abs_add_le _ _).trans (by linarith [abs_sin_le_one (p/2),abs_sin_le_one (q/2)])
  have U:=mul_le_mul (half_sin_diff p q) S (abs_nonneg _) (by positivity:0≤|p-q|/2)
  have V:=mul_le_mul_of_nonneg_left U (show 0≤16*g^2 by positivity)
  have W:=mul_le_mul_of_nonneg_left P (abs_nonneg (energy g p-energy g q))
  nlinarith only [D,V,W]

theorem quotient_diff_bound {a b c d:ℝ}(C:1≤c)(D:1≤d):
    |a/c-b/d|≤|a-b|+|b| *|c-d|:=by
  have C0:0<c:=by linarith
  have D0:0<d:=by linarith
  rw [show a/c-b/d=(a-b)/c+b*(d-c)/(c*d) by field_simp [C0.ne',D0.ne'];ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos C0,abs_div,abs_mul,abs_of_pos (mul_pos C0 D0),abs_sub_comm d c]
  have K:1≤c*d:=by nlinarith [mul_nonneg (show 0≤c-1 by linarith) (show 0≤d-1 by linarith)]
  exact add_le_add (div_le_self (abs_nonneg _) C) (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) K)

def ampCap (g:ℝ):ℝ:=|g| *(2+32*g^2)

theorem amplitude_diff(g p q:ℝ):|amplitude g p-amplitude g q|≤ampCap g*|p-q|:=by
  have P:1≤1+energy g p:=by linarith [energy_ge_one g p]
  have Q:1≤1+energy g q:=by linarith [energy_ge_one g q]
  unfold amplitude ρ ampCap
  rw [←mul_sub,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have X:=quotient_diff_bound (a:=4*Real.sin (p/2)) (b:=4*Real.sin (q/2)) P Q
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4),add_sub_add_left_eq_sub,abs_mul,
    abs_of_pos (by norm_num:(0:ℝ)<4)] at X
  apply X.trans
  have S:=half_sin_diff p q
  have E:=energy_diff g p q
  have T:=mul_le_mul (abs_sin_le_one (q/2)) E (abs_nonneg _) (by norm_num:0≤(1:ℝ))
  nlinarith

theorem charge_diff {g p q:ℝ}(P:|amplitude g p|≤1/2)(Q:|amplitude g q|≤1/2)(n:ℕ):
    |chargeReal g p n-chargeReal g q n|≤(2*ampCap g+1)*(1/2:ℝ)^n*|p-q|:=by
  let N:ℝ:=(n:ℝ)+1
  let r:ℝ:=1/2
  let a:=amplitude g p
  let b:=amplitude g q
  let s:=Real.sin (N*(p/2))
  let t:=Real.sin (N*(q/2))
  have N0:0<N:=by unfold N;positivity
  have R:0≤r:=by norm_num [r]
  have A:|a-b|≤ampCap g*|p-q|:=amplitude_diff g p q
  have B:|a^(n+1)-b^(n+1)|≤ampCap g*|p-q| *N*r^n:=by
    refine (abs_pow_sub_pow_le (a:=a) (b:=b) (n:=n+1)).trans ?_
    simp only [Nat.cast_succ,Nat.add_sub_cancel]
    have K:max |a| |b|≤r:=max_le P Q
    have M:0≤max |a| |b|:=(abs_nonneg _).trans (le_max_left _ _)
    unfold N
    gcongr <;> unfold ampCap <;> positivity
  have C:|s-t|≤N*|p-q|/2:=by
    unfold s t
    have E:=abs_sin_sub_sin_le (N*(p/2)) (N*(q/2))
    rw [←mul_sub,abs_mul,abs_of_pos N0,←sub_div,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] at E
    simpa only [mul_div_assoc] using E
  have D:|b|^(n+1)≤r^(n+1):=pow_le_pow_left₀ (abs_nonneg _) Q _
  have F:|s|≤1:=abs_sin_le_one _
  have E:0≤ampCap g:=by unfold ampCap;positivity
  change |2*a^(n+1)*s/N-2*b^(n+1)*t/N|≤_
  rw [show 2*a^(n+1)*s/N-2*b^(n+1)*t/N=
      2*((a^(n+1)-b^(n+1))*s+b^(n+1)*(s-t))/N by ring,
    abs_div,abs_of_pos N0,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),div_le_iff₀ N0]
  have U:=abs_add_le ((a^(n+1)-b^(n+1))*s) (b^(n+1)*(s-t))
  rw [abs_mul,abs_mul,abs_pow] at U
  have V:=mul_le_mul B F (abs_nonneg _) (by positivity)
  have W:=mul_le_mul D C (abs_nonneg _) (by positivity)
  have Z:=mul_le_mul_of_nonneg_left (U.trans (add_le_add V W)) (show 0≤(2:ℝ) by norm_num)
  rw [mul_one,show r^(n+1)=r^n*r from pow_succ r n] at Z
  change 2*|((a^(n+1)-b^(n+1))*s+b^(n+1)*(s-t))|≤(2*ampCap g+1)*r^n*|p-q| *N
  have M:0≤r^n*|p-q| *N:=by positivity
  dsimp [r] at Z M ⊢
  nlinarith only [Z,M]

#print axioms amplitude_diff
#print axioms charge_diff
end AdS5CFT4.Perturbative.BES
