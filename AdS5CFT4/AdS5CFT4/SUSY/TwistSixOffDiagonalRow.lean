import AdS5CFT4.SUSY.HahnSupergravityWave
import AdS5CFT4.SUSY.OneLoopMellinTriple

/-! # Actual mixed-charge 2233 tree: its first logarithmic Mellin row
The unit-normalized M²²³³ is 12/[(s−2)(t−3)(u−3)] in units of 1/c,
with s+t+u=6 (Alday/Bissi/Perlmutter, arXiv:1809.10670, (2.20)).
The unequal outer Γ(2−p)Γ(3−p) first form a double pole at p=3, not
p=2. Evaluate the actual remaining Fourier integral on Re(t/2)=1/2,
where every shifted Gamma argument has positive real part. -/
open Real MeasureTheory Filter FourierTransform
open scoped Topology FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.MixedRow
open BetaContour StrongIntegrated Hahn OneLoopLC AdS4CFT3.MellinContactDoubleFourier

def amp (s t:ℂ):=12/((s-2)*(t-3)*((6-s-t)-3))
def tLine (y:ℝ):ℂ:=1+2*freq y
def row (V:ℝ):ℂ:=(V:ℂ)⁻¹^2*∫y,W 3 2 (log V) y*amp 6 (tLine y)
def integrand (z x:ℝ):=density 4 4 x/(1-z*sigmoid x)^5

theorem mixed_pole:Tendsto (fun h:ℂ↦h^2*Complex.Gamma (-1-h)*Complex.Gamma (-h)) hole (𝓝 (-1)):=by
  have I:Tendsto (fun h:ℂ↦h) hole (𝓝 0):=nhdsWithin_le_nhds
  have D:Tendsto (fun h:ℂ↦ -1-h) hole (𝓝 (-1)):=by simpa using I.const_sub (-1)
  have L:= (gamma_limits 0).div D (by norm_num)
  norm_num at L
  apply L.congr'
  filter_upwards [D.eventually_ne (by norm_num:(-1:ℂ)≠0)] with h n
  have G:Complex.Gamma (-h)=(-1-h)*Complex.Gamma (-1-h):=by
    rw [←Complex.Gamma_add_one _ n];congr 1;ring
  change cancelGamma 0 h/(-1-h)=_;unfold cancelGamma;norm_num;rw [G];field_simp [n] <;>ring

theorem mixed_rational (y:ℝ):
    amp 6 (tLine y)=(3/4:ℂ)/((2+freq y)*(1-freq y)):=by
  unfold amp tLine;have X:2+freq y≠0:=by intro x;have H:=congrArg Complex.re x;norm_num [freq] at H
  have Y:1-freq y≠0:=by intro x;have H:=congrArg Complex.re x;norm_num [freq] at H
  rw [show (1:ℂ)+2*freq y-3= -2*(1-freq y) by ring,show (6:ℂ)-6-(1+2*freq y)-3= -2*(2+freq y) by ring]
  field_simp [X,Y];ring

theorem reduced (v y:ℝ):W 3 2 v y*amp 6 (tLine y)=(3/4:ℂ)*(phase y v*(pair 2 1 y*pair 3 2 y)):=by
  have J:=shifted (a:=2) (b:=1) (by norm_num) (by norm_num) y
  have K:=shifted (a:=3) (b:=1) (by norm_num) (by norm_num) y
  have X:2+freq y≠0:=by intro x;have H:=congrArg Complex.re x;norm_num [freq] at H
  have Y:1-freq y≠0:=by intro x;have H:=congrArg Complex.re x;norm_num [freq] at H
  norm_num at J K;rw [mixed_rational];unfold W;rw [K.2,J.1];field_simp [X,Y] <;>ring

theorem convolution (v:ℝ):
    (∫y,phase y v*(pair 2 1 y*pair 3 2 y))=48*∫x,profile 2 1 x*profile 2 3 (x+v):=by
  have H:=translated (modF 3 2 v) (profile 2 1) (mod_cont (by norm_num) (by norm_num) v) (cp _ _) (mod_int (by norm_num) (by norm_num) v) (ip (by norm_num) (by norm_num)) 0
  simp only [add_zero,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at H
  simp_rw [mod_transform (a:=3) (b:=2) (by norm_num) (by norm_num)] at H
  rw [←H,←integral_const_mul];apply integral_congr_ae;filter_upwards with y
  rw [pair_ft (a:=2) (b:=1) (by norm_num) (by norm_num),pair_ft (a:=3) (b:=2) (by norm_num) (by norm_num)]
  unfold modF
  norm_num [show (2:ℝ)+1=(2:ℕ)+1 by norm_num,show (3:ℝ)+2=((4:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];ring

theorem density_eq {V:ℝ}(v:0<V)(x:ℝ):
    profile 2 1 x*profile 2 3 (x+log V)=((V^2*integrand (1-V) x:ℝ):ℂ):=by
  change profile ((2:ℕ):ℝ) ((1:ℕ):ℝ) x*profile ((2:ℕ):ℝ) ((3:ℕ):ℝ) (x+log V)=_
  rw [nat_profile,nat_profile,←Complex.ofReal_mul];congr 1
  let d:=1-(1-V)*sigmoid x
  have n:d≠0:=by have h:=sigmoid_lt_one x;have p:=mul_pos v (sigmoid_pos x);unfold d;exact (by linarith:0<1-(1-V)*sigmoid x).ne'
  have S:sigmoid (x+log V)=V*sigmoid x/d:=by rw [sigmoid_shift,exp_log v]
  have T:1-sigmoid (x+log V)=(1-sigmoid x)/d:=by rw [S];apply (eq_div_iff n).mpr;rw [sub_mul,one_mul,div_mul_cancel₀ _ n];unfold d;ring
  unfold integrand density;rw [T,S];change _=V^2*(sigmoid x^4*(1-sigmoid x)^4/d^5)
  field_simp [n] <;>ring

theorem euler_value {V:ℝ}(v:0<V):row V=((36*(∫x,integrand (1-V) x):ℝ):ℂ):=by
  unfold row;simp_rw [reduced];rw [integral_const_mul,convolution];simp_rw [density_eq v]
  have C:(∫x,(V^2*integrand (1-V) x:ℝ):ℂ)=((V^2*(∫x,integrand (1-V) x):ℝ):ℂ):=by
    rw [←integral_const_mul];exact integral_ofReal
  rw [C];push_cast;field_simp [Complex.ofReal_ne_zero.mpr v.ne'];ring

#print axioms mixed_pole
#print axioms euler_value
end AdS5CFT4.SUSY.MixedRow
