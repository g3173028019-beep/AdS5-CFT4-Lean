import AdS5CFT4.Localization.DefectBPSWeakData
import AdS5CFT4.Localization.CuspLaurentBase
/-! Normalized genuine Bessel sums in the curvature contour at small
real g. Source: 1510.02098 App.D.5 and 2203.09556 Eq.A.10. The
deformed Bessel argument at φ=0 is 4πg; S0 starts at I3 and S1 at
2I2/π. Their true normalized sums extend jointly continuously to g=0
by a summable uniform geometric bound, including x on the full circle. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.WilsonZeros
open AdS5CFT4.Localization.DefectBPS

def a(g:ℝ):ℝ:=2*Real.pi*g
def uArg(g:ℝ):ℝ:=a g^2
def radius:ℝ:=1/(4*Real.pi)
def box:Set (ℝ×ℝ):=Icc (-radius) radius ×ˢ univ
def shiftBound:ℝ:=∑'k:ℕ,(1:ℝ)^k/k.factorial

lemma radius_pos:0 < radius:=by unfold radius;positivity
lemma shiftBound_nonneg:0 ≤ shiftBound:=tsum_nonneg (fun _=>by positivity)
lemma uArg_small{g:ℝ}(G:g∈Icc (-radius) radius):0 ≤ uArg g ∧ uArg g ≤ 1/4:=by
  have H:|g| ≤ radius:=abs_le.mpr G
  have A:|a g| ≤ 1/2:=by
    unfold a
    rw [abs_mul,abs_of_nonneg (by positivity:0 ≤ 2*Real.pi)]
    have L:=mul_le_mul_of_nonneg_left H (by positivity:0 ≤ 2*Real.pi)
    unfold radius at L
    field_simp [Real.pi_ne_zero] at L
    linarith only [L]
  unfold uArg
  exact ⟨sq_nonneg _,by nlinarith [pow_le_pow_left₀ (abs_nonneg (a g)) A 2,sq_abs (a g)]⟩

lemma shift_uniform(a:ℕ)(z:ℝ)(Z:|z| ≤ 1):‖shiftBessel a z‖ ≤ shiftBound:=by
  unfold shiftBessel shiftBound
  have I:=Real.summable_pow_div_factorial 1
  have S:Summable (fun k=>‖shiftTerm a k z‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>shift_bound a k Z zero_le_one) I
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum (fun k=>shift_bound a k Z zero_le_one) I)

@[fun_prop] lemma shift_cont(n:ℕ):Continuous (shiftBessel n):=
  continuous_iff_continuousAt.mpr (fun z=>(shift_hasDeriv n z).continuousAt)
@[fun_prop] lemma uArg_cont:Continuous uArg:=by unfold uArg a;fun_prop

def b1(g:ℝ):ℂ:=(2*Real.pi*shiftBessel 1 (uArg g):ℝ)
def b2(g:ℝ):ℂ:=((2*Real.pi)^2*shiftBessel 2 (uArg g):ℝ)
@[fun_prop] lemma b1_cont:Continuous b1:=by unfold b1;fun_prop
@[fun_prop] lemma b2_cont:Continuous b2:=by unfold b2;fun_prop
lemma b1_zero:b1 0=2*(Real.pi:ℂ):=by norm_num [b1,uArg,a,shift_at_zero]
lemma b2_zero:b2 0=2*(Real.pi:ℂ)^2:=by norm_num [b2,uArg,a,shift_at_zero];ring

def s0Term(n:ℕ)(p:ℝ×ℝ):ℂ:=
  (((2*Real.pi)^3*(uArg p.1)^n*shiftBessel (2*n+3) (uArg p.1):ℝ):ℂ)*
     char (-(2*(n:ℤ)+3)) p.2
def s1Term(n:ℕ)(p:ℝ×ℝ):ℂ:=
  ((((2*(n:ℝ)+2)/Real.pi)*(2*Real.pi)^2*(uArg p.1)^n*shiftBessel (2*n+2) (uArg p.1):ℝ):ℂ)*
     char (-(2*(n:ℤ)+2)) p.2
def s0N(p:ℝ×ℝ):ℂ:=∑'n:ℕ,s0Term n p
def s1N(p:ℝ×ℝ):ℂ:=∑'n:ℕ,s1Term n p

lemma s0_bound(n:ℕ)(p:ℝ×ℝ)(P:p∈box):
    ‖s0Term n p‖ ≤ (2*Real.pi)^3*shiftBound*(1/4:ℝ)^n:=by
  have U:=uArg_small P.1
  have H:|uArg p.1| ≤ 1:=by rw [abs_of_nonneg U.1];linarith [U.2]
  unfold s0Term
  rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simp only [abs_mul,abs_pow,abs_of_nonneg (by positivity:0 ≤ 2*Real.pi),abs_of_nonneg U.1]
  have S:=shift_uniform (2*n+3) (uArg p.1) H
  rw [Real.norm_eq_abs] at S
  have L:=mul_le_mul (pow_le_pow_left₀ U.1 U.2 n) S (abs_nonneg _) (by positivity :0 ≤ (1/4:ℝ)^n)
  have J:=mul_le_mul_of_nonneg_left L (by positivity:0 ≤ (2*Real.pi)^3)
  linarith only [J]

lemma s1_bound(n:ℕ)(p:ℝ×ℝ)(P:p∈box):
    ‖s1Term n p‖ ≤ ((2*(n:ℝ)+2)/Real.pi)*((2*Real.pi)^2*shiftBound)*(1/4:ℝ)^n:=by
  have U:=uArg_small P.1
  have H:|uArg p.1| ≤ 1:=by rw [abs_of_nonneg U.1];linarith [U.2]
  unfold s1Term
  rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simp only [abs_mul,abs_pow,abs_of_nonneg (by positivity:0 ≤ (2*(n:ℝ)+2)/Real.pi),
    abs_of_nonneg (by positivity:0 ≤ 2*Real.pi),abs_of_nonneg U.1]
  have S:=shift_uniform (2*n+2) (uArg p.1) H
  rw [Real.norm_eq_abs] at S
  have L:=mul_le_mul (pow_le_pow_left₀ U.1 U.2 n) S (abs_nonneg _) (by positivity:0 ≤ (1/4:ℝ)^n)
  have J:=mul_le_mul_of_nonneg_left L (by positivity :0 ≤ ((2*(n:ℝ)+2)/Real.pi)*(2*Real.pi)^2)
  linarith only [J]

lemma s0_majorant:Summable (fun n:ℕ=>(2*Real.pi)^3*shiftBound*(1/4:ℝ)^n):=
  (summable_geometric_of_lt_one (by norm_num :0 ≤ (1/4:ℝ)) (by norm_num)).mul_left _
lemma s1_majorant:Summable (fun n:ℕ=>((2*(n:ℝ)+2)/Real.pi)*((2*Real.pi)^2*shiftBound)*(1/4:ℝ)^n):=by
  have A:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=(1/4:ℝ)) (by norm_num)
  simp only [pow_one] at A
  have B:=summable_geometric_of_lt_one (by norm_num:0 ≤ (1/4:ℝ)) (by norm_num)
  have T:Summable (fun n:ℕ=>(2/Real.pi*((2*Real.pi)^2*shiftBound))*((n:ℝ)*(1/4:ℝ)^n)+
      (2/Real.pi*((2*Real.pi)^2*shiftBound))*(1/4:ℝ)^n):=(A.mul_left _).add (B.mul_left _)
  apply T.congr
  intro n;ring

lemma s0_cont:ContinuousOn s0N box:=by
  unfold s0N
  apply continuousOn_tsum (fun n=>(show Continuous (s0Term n) by unfold s0Term;fun_prop).continuousOn)
    s0_majorant s0_bound
lemma s1_cont:ContinuousOn s1N box:=by
  unfold s1N
  apply continuousOn_tsum (fun n=>(show Continuous (s1Term n) by unfold s1Term;fun_prop).continuousOn)
    s1_majorant s1_bound

lemma s0_summable(p:ℝ×ℝ)(P:p∈box):Summable (fun n=>s0Term n p):=
  s0_majorant.of_norm_bounded (fun n=>s0_bound n p P)
lemma s1_summable(p:ℝ×ℝ)(P:p∈box):Summable (fun n=>s1Term n p):=
  s1_majorant.of_norm_bounded (fun n=>s1_bound n p P)
lemma s0_zero(t:ℝ):s0N (0,t)=(4/3:ℂ)*(Real.pi:ℂ)^3*char (-3) t:=by
  unfold s0N
  rw [tsum_eq_single 0]
  · norm_num [s0Term,uArg,a,shift_at_zero]
    ring <;> simp
  · intro n N
    simp [s0Term,uArg,a,zero_pow N]
lemma s1_zero(t:ℝ):s1N (0,t)=4*(Real.pi:ℂ)*char (-2) t:=by
  unfold s1N
  rw [tsum_eq_single 0]
  · norm_num [s1Term,uArg,a,shift_at_zero]
    field_simp [Real.pi_ne_zero]
    ring <;> simp
  · intro n N
    simp [s1Term,uArg,a,zero_pow N]

#print axioms s0_cont
#print axioms s1_cont
#print axioms s1_zero
end AdS5CFT4.Localization.CurvatureContour
