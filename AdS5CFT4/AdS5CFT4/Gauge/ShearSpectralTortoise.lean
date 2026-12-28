import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/-! # Actual positive Euclidean optical radius of the Schwarzschild shear
In scaled coordinates s=z/z_h, T'(s)=1/(1-s⁴). Keeping its whole
range, rather than expanding the blackening factor at the horizon,
gives a global bound on the high-frequency perturbation. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Filter Set MeasureTheory
open scoped Topology
def T (s:ℝ):=(log (1+s)-log (1-s))/4+arctan s/2
def black (s:ℝ):=1-s^4
def k (s:ℝ):=(T s ^3-s^3)/(s^3*T s ^4)
@[simp] theorem T0:T 0=0:=by simp [T]
theorem dT {s:ℝ} (h:s∈Ioo (-1:ℝ) 1):HasDerivAt T (1/black s) s:=by
  have d:=hasDerivAt_id s
  have a:=((d.const_add 1).log (by dsimp;linarith [h.1]:1+id s≠0)).sub (((d.neg.const_add 1).log (by dsimp;linarith [h.2]:1+ -id s≠0)))
  have ss : s^2<1 := by nlinarith only [mul_pos (by linarith [h.1]:0<1+s) (by linarith [h.2]:0<1-s)]
  have den : 1-s^4≠0 := by nlinarith only [mul_pos (by linarith:0<1-s^2) (show 0<1+s^2 by positivity)]
  convert (a.div_const 4).add ((hasDerivAt_arctan s).div_const 2) using 1
  · funext y;change T y=((log (1+y)-log (1+ -y))/4+arctan y/2);simp [T,sub_eq_add_neg]
  · dsimp [black];field_simp [den,show 1+s≠0 by linarith [h.1],show 1-s≠0 by linarith [h.2],show 1+ -s≠0 by linarith [h.2],show 1+s^2≠0 by positivity];ring
theorem bpos {s:ℝ} (h:s∈Ico (0:ℝ) 1):0<black s:=sub_pos.mpr (pow_lt_one₀ h.1 h.2 (by decide))
theorem deviation {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    s^5/5 ≤ T s-s ∧ T s-s ≤ s^5/(5*black s):=by
  have intb (x:ℝ) (hx:x∈(uIcc 0 s)):x∈Ico (0:ℝ) 1:=by
    rw [uIcc_of_le h.1.le] at hx;exact ⟨hx.1,hx.2.trans_lt h.2⟩
  have cc:ContinuousOn (fun x:ℝ=>x^4/black x) (uIcc 0 s):=by
    have cb:ContinuousOn black (uIcc 0 s):=by unfold black;fun_prop
    apply (continuous_id.pow 4).continuousOn.div cb
    intro x hx;exact (bpos (intb x hx)).ne'
  have ic:=cc.intervalIntegrable (μ:=volume)
  have eq:(∫ x in (0:ℝ)..s,x^4/black x)=T s-s:=by
    have v:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=>T x-x) (fun x hx=>
      ((dT ⟨by linarith [(intb x hx).1],(intb x hx).2⟩).sub (hasDerivAt_id x)).congr_deriv (show 1/black x-1=x^4/black x by field_simp [(bpos (intb x hx)).ne'];unfold black;ring)) ic
    simpa using v
  have p:IntervalIntegrable (fun x:ℝ=>x^4) volume 0 s:=(continuous_id.pow 4).intervalIntegrable _ _
  have a:=intervalIntegral.integral_mono_on h.1.le p ic (fun x hx=>by
    have n:=bpos (intb x (by rwa [uIcc_of_le h.1.le]));apply (le_div_iff₀ n).mpr
    unfold black;nlinarith [sq_nonneg (x^4)])
  have b:=intervalIntegral.integral_mono_on h.1.le ic (p.div_const (black s)) (fun x hx=>by
    have n:=bpos (intb x (by rwa [uIcc_of_le h.1.le]));have ns:=bpos ⟨h.1.le,h.2⟩
    exact div_le_div_of_nonneg_left (by positivity) ns (sub_le_sub_left (pow_le_pow_left₀ hx.1 hx.2 4) 1))
  rw [eq] at a b;rw [intervalIntegral.integral_div,integral_pow] at b;rw [integral_pow] at a;norm_num at a b
  exact ⟨a,by simpa [div_div] using b⟩
theorem T_ge {s:ℝ} (h:s∈Ioo (0:ℝ) 1):s≤T s:=by linarith [(deviation h).1,show 0≤s^5 by exact pow_nonneg h.1.le _]
theorem factors {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    k s=((T s-s)/s^5)*(s/T s)^2*(1+s/T s+(s/T s)^2):=by
  have p:=h.1.trans_le (T_ge h);unfold k;field_simp [h.1.ne',p.ne'];ring
theorem global_k {s:ℝ} (h:s∈Ioo (0:ℝ) 1):0≤k s ∧ k s≤16:=by
  have S:=h.1;have t:=T_ge h;have p:=S.trans_le t
  have n:=deviation h
  constructor
  · unfold k;exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ S.le t 3)) (by positivity)
  · by_cases sm:s≤1/2
    · have q:0≤s/T s:=div_nonneg S.le p.le
      have q1:s/T s≤1:=(div_le_one p).mpr t
      have b:1/2≤black s:=by unfold black;have b4:=pow_le_pow_left₀ S.le sm 4;norm_num at b4;linarith
      have v:(T s-s)/s^5≤1:=by apply (div_le_one (by positivity)).mpr;apply n.2.trans;apply (div_le_iff₀ (by linarith:0<5*black s)).mpr;nlinarith [mul_nonneg (show 0≤s^5 by positivity) (show 0≤5*black s-1 by linarith)]
      have s2:(s/T s)^2≤1:=by nlinarith only [mul_nonneg q (sub_nonneg.mpr q1),q1]
      have zz:0≤(T s-s)/s^5:=div_nonneg (sub_nonneg.mpr t) (pow_nonneg S.le _)
      rw [factors h]
      apply le_trans (mul_le_mul (mul_le_mul v s2 (sq_nonneg _) zero_le_one) (show 1+s/T s+(s/T s)^2≤3 by linarith) (by positivity) (by norm_num : (0:ℝ)≤1*1));norm_num
    · have s2:1/2≤s:=by linarith
      have q:1/16≤s^3*T s:=by calc (1/16:ℝ)=(1/2)^3*(1/2):=by norm_num
                                    _≤_:=by gcongr <;>linarith
      unfold k;apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [show 0≤s^3 by positivity,mul_nonneg (show 0≤T s^3 by positivity) (show 0≤16*(s^3*T s)-1 by linarith)]
#print axioms deviation
#print axioms global_k
end AdS5CFT4.Gauge.ShearSpectral
