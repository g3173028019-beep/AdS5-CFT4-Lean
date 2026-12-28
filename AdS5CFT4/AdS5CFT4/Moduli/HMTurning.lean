import AdS5CFT4.Moduli.HMWorldArea
/-! Conserved interior energy for the actual uncharged AdS5 brane,
with physical areal coordinate x=r/H, not the AdS4 charge polynomial.
The simple turning root is resolved by x=a+y²; at the limiting interior
tube it becomes a double root. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Set Filter Black Trailing
def critical:ℝ:=1/sqrt (sqrt 3)
def eng(a:ℝ):ℝ:=a*sqrt (1-a^4)
def eps(a:ℝ):ℝ:=3*a^4-1
def depth(a y:ℝ):ℝ:=a+y^2
def unscaledF(x:ℝ):ℝ:=x^2-1/x^2
def d2(a y:ℝ):ℝ:=(depth a y+a)*(eps a+y^2*(depth a y+a)*((depth a y)^2+2*a^2))
def tipD(a y:ℝ):ℝ:=sqrt (d2 a y)
def S(a y:ℝ):ℝ:=y*tipD a y
theorem critical_pos:0<critical:=by unfold critical;positivity
theorem crit_fourth:3*critical^4=1:=by
  have s:=sq_sqrt (show 0≤(3:ℝ) by norm_num);have t:=sq_sqrt (sqrt_nonneg (3:ℝ))
  unfold critical;rw [div_pow];norm_num1
  rw [show sqrt (sqrt 3)^4=(sqrt (sqrt 3)^2)^2 by ring,t,s];norm_num
theorem crit_lt:critical<1:=by by_contra h;have E:=pow_le_pow_left₀ (a:=1) (by norm_num) (le_of_not_gt h) 4;norm_num at E;nlinarith only [E,crit_fourth]
theorem eng_sq {a:ℝ}(hp:0≤a)(hu:a≤1):eng a^2=a^2*(1-a^4):=by
  rw [eng,mul_pow,sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hp hu))]
theorem energy_gap {x:ℝ}(hx:0≤x)(hu:x≤1):
    eng critical^2-eng x^2=(x^2-critical^2)^2*(x^2+2*critical^2):=by
  rw [eng_sq critical_pos.le crit_lt.le,eng_sq hx hu]
  linear_combination (x^2-critical^2)*crit_fourth
theorem unique_tube {x:ℝ}(hx:0≤x)(hu:x≤1):eng x≤eng critical ∧ (eng x=eng critical↔x=critical):=by
  have gap:=energy_gap hx hu;have sec:0<x^2+2*critical^2:=by positivity [critical_pos]
  have pos:0≤eng critical:=by unfold eng;positivity [critical_pos]
  have px:0≤eng x:=by unfold eng;positivity
  constructor
  · apply (sq_le_sq₀ px pos).mp;nlinarith only [gap,mul_nonneg (sq_nonneg (x^2-critical^2)) sec.le]
  · constructor
    · intro e;rw [e,sub_self] at gap;have z:=sq_eq_zero_iff.mp ((mul_eq_zero.mp gap.symm).resolve_right sec.ne')
      exact (sq_eq_sq₀ hx critical_pos.le).mp (sub_eq_zero.mp z)
    · rintro rfl;rfl
theorem eps_pos {a:ℝ}(h:critical<a):0<eps a:=by
  have e:=pow_lt_pow_left₀ h critical_pos.le (by decide:4≠0)
  unfold eps;linarith [crit_fourth]
theorem eng_pos {a:ℝ}(h:a∈Ioo critical 1):0<eng a:=by
  have p:=critical_pos.trans h.1;unfold eng;exact mul_pos p (sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ p.le h.2 (by decide))))
theorem depth_pos {a:ℝ}(h:critical<a)(y:ℝ):0<depth a y:=by unfold depth;positivity [critical_pos.trans h]
theorem d_positive {a:ℝ}(h:critical<a)(y:ℝ):0<d2 a y:=by unfold d2;positivity [eps_pos h,depth_pos h y,critical_pos.trans h]
theorem tipD_pos {a:ℝ}(h:critical<a)(y:ℝ):0<tipD a y:=sqrt_pos.mpr (d_positive h y)
theorem signed_identity {a:ℝ}(h:a∈Ioo critical 1)(y:ℝ):
    S a y^2=eng a^2+(depth a y)^6-(depth a y)^2:=by
  rw [S,mul_pow,tipD,sq_sqrt (d_positive h.1 y).le,eng_sq (critical_pos.trans h.1).le h.2.le]
  unfold d2 depth eps;ring
theorem actual_potential {L H x:ℝ}(hL:0<L)(hH:0<H)(hx:0<x):
    (B L (H*x))^2*lapse L H (H*x)=H^6/L^6*(x^6-x^2):=by
  unfold B lapse;field_simp [hL.ne',hH.ne',hx.ne'] <;> ring
theorem velocity_formula:eng critical=sqrt 2/(sqrt 3*sqrt (sqrt 3)):=by
  have s3:=sq_sqrt (show 0≤(3:ℝ) by norm_num);have p:=critical_pos
  have u:1-critical^4=(2:ℝ)/3:=by linarith [crit_fourth]
  rw [eng,u,sqrt_div (by norm_num),critical];ring
#print axioms unique_tube
#print axioms signed_identity
#print axioms actual_potential
end AdS5CFT4.Moduli.HM
