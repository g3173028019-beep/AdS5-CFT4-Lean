import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.BulkPointDContact
open Real Filter Set
open scoped Topology
/-- Standard Dbar1111 branch formulae, Fitzpatrick–Kaplan
arXiv:1601.06164 App.A.2–4. Here a,b are the principal real
Li₂(x), Li₂(y) values on 0<y<x<1; they cancel in the jump.
The monodromy path itself is the stated historical input. -/
def ell(x y:ℝ):ℝ:=log x+log y
def ellb(x y:ℝ):ℝ:=log (1-x)-log (1-y)
def eu(x y a b:ℝ):ℂ:=((2*a-2*b+ell x y*ellb x y:ℝ):ℂ)/((x-y:ℝ):ℂ)
def chaos(x y a b:ℝ):ℂ:=(((2*a-2*b:ℝ):ℂ)+((4*π*log x:ℝ):ℂ)*Complex.I+((ell x y:ℝ):ℂ)*(((ellb x y:ℝ):ℂ)-((2*π:ℝ):ℂ)*Complex.I))/((x-y:ℝ):ℂ)
def scatter(x y a b:ℝ):ℂ:=(((2*a-2*b:ℝ):ℂ)+((4*π*log x:ℝ):ℂ)*Complex.I+(((ell x y:ℝ):ℂ)+((2*π:ℝ):ℂ)*Complex.I)*(((ellb x y:ℝ):ℂ)-((2*π:ℝ):ℂ)*Complex.I))/((x-y:ℝ):ℂ)
theorem exact_real_sheets(x y a b:ℝ):
 (chaos x y a b-eu x y a b).re=0∧(scatter x y a b-eu x y a b).re=4*π^2/(x-y):=by
 constructor <;>simp only [chaos,eu,scatter,Complex.sub_re,Complex.div_ofReal_re,Complex.add_re,Complex.mul_re,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;>ring

def disc(U V:ℝ):ℝ:=(1+U-V)^2-4*U
def slope(U V:ℝ):ℝ:=1+V-U
def jump(U V:ℝ):ℝ:=4*π^2/sqrt (disc U V)
def jump1(U V:ℝ):ℝ:=4*π^2*slope U V/(sqrt (disc U V))^3
def jump2(U V:ℝ):ℝ:=4*π^2*((slope U V-U)/(sqrt (disc U V))^3+3*U*(slope U V)^2/(sqrt (disc U V))^5)
lemma disc_roots(x y:ℝ):disc (x*y) ((1-x)*(1-y))=(x-y)^2:=by unfold disc;ring
theorem true_seed_sheet{x y:ℝ}(h:y<x)(a b:ℝ):(scatter x y a b-eu x y a b).re=jump (x*y) ((1-x)*(1-y)):=by
 rw [(exact_real_sheets x y a b).2,jump,disc_roots,sqrt_sq_eq_abs,abs_of_pos (sub_pos.mpr h)]
lemma disc_jet(U V:ℝ):HasDerivAt (fun x=>disc x V) (-2*slope U V) U:=by
 convert ((((hasDerivAt_id' U).const_add 1).sub_const V).pow 2).sub ((hasDerivAt_id' U).const_mul 4) using 1
 · funext x;unfold disc;simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply] <;>ring
 · unfold slope;ring
lemma sqrt_jet{U V:ℝ}(h:0<disc U V):HasDerivAt (fun x=>sqrt (disc x V)) (-slope U V/sqrt (disc U V)) U:=by
 convert (hasDerivAt_sqrt h.ne').comp U (disc_jet U V) using 1
 · rfl
 · field_simp [(sqrt_pos.mpr h).ne'] <;>ring
lemma jump_jet{U V:ℝ}(h:0<disc U V):HasDerivAt (fun x=>jump x V) (jump1 U V) U:=by
 convert (hasDerivAt_const U (4*π^2)).div (sqrt_jet h) (sqrt_pos.mpr h).ne' using 1
 · rfl
 · unfold jump1;field_simp [(sqrt_pos.mpr h).ne'] <;>ring
lemma marked_jet{U V:ℝ}(h:0<disc U V):HasDerivAt (fun x=>x*jump1 x V) (jump2 U V) U:=by
 have S:HasDerivAt (fun x=>slope x V) (-1) U:=by convert (hasDerivAt_const U (1+V)).sub (hasDerivAt_id U) using 1 <;>first | rfl | norm_num
 have N:=((hasDerivAt_id' U).mul S).const_mul (4*π^2)
 have D:=(sqrt_jet h).pow 3
 convert N.div D (pow_ne_zero _ (sqrt_pos.mpr h).ne') using 1
 · funext x;unfold jump1;simp only [Pi.mul_apply,Pi.div_apply,Pi.pow_apply];ring
 · unfold jump2; simp only [Pi.mul_apply,Pi.pow_apply]; field_simp [(sqrt_pos.mpr h).ne'] <;>ring
/-- Dbar raising, as in arXiv:0707.0424 A.11: D2211=−∂UΦ,
D2222=(−1−U∂U)D2211. Analytic continuation of these standard
reduced Witten relations is the input; here ∂U is the true real
chart derivative commuting with taking real part. -/
def raised(U V:ℝ):ℝ:=deriv (fun x=>x*deriv (fun y=>jump y V) x) U
theorem actual_raised{U V:ℝ}(h:0<disc U V):raised U V=jump2 U V:=by
 have C:Continuous (fun x=>disc x V):=by unfold disc;fun_prop
 have E:(fun x=>x*deriv (fun y=>jump y V) x)=ᶠ[𝓝 U](fun x=>x*jump1 x V):=by
  filter_upwards [(isOpen_lt (continuous_const : Continuous (fun _ : ℝ=> (0:ℝ))) C).mem_nhds (show U ∈ {b | (0:ℝ)<disc b V} from h)] with x hx
  rw [(jump_jet hx).deriv]
 rw [raised,E.deriv_eq,(marked_jet h).deriv]

def Ucurve(s t:ℝ):ℝ:=s^2-t^2/4
def Vcurve(s t:ℝ):ℝ:=(1-s)^2-t^2/4
lemma curve_disc(s t:ℝ):disc (Ucurve s t) (Vcurve s t)=t^2:=by unfold Ucurve Vcurve disc;ring
lemma curve_slope(s t:ℝ):slope (Ucurve s t) (Vcurve s t)=2*(1-s):=by unfold slope Ucurve Vcurve;ring
theorem exact_bulkpoint_scaled(s t:ℝ)(ht:0<t):t^5*raised (Ucurve s t) (Vcurve s t)=4*π^2*((2*(1-s)-Ucurve s t)*t^2+3*Ucurve s t*(2*(1-s))^2):=by
 rw [actual_raised (by rw [curve_disc];positivity),jump2,curve_disc,curve_slope,sqrt_sq_eq_abs,abs_of_pos ht]
 field_simp [ht.ne'] <;>ring

theorem actual_bulkpoint_limit(s:ℝ):Tendsto (fun t=>t^5*raised (Ucurve s t) (Vcurve s t)) (𝓝[>] 0) (𝓝 (48*π^2*s^2*(1-s)^2)):=by
 have C:Continuous (fun t:ℝ=>4*π^2*((2*(1-s)-Ucurve s t)*t^2+3*Ucurve s t*(2*(1-s))^2)):=by unfold Ucurve;fun_prop
 have H:=C.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 have A:4*π^2*((2*(1-s)-Ucurve s 0)*0^2+3*Ucurve s 0*(2*(1-s))^2)=48*π^2*s^2*(1-s)^2:=by norm_num [Ucurve];ring
 rw [A] at H;apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 exact (exact_bulkpoint_scaled s t ht).symm
/-- Historical BF unit bulk leg norm 1/(2π²L³), raw D2222
contact coefficient π²/2 and vertex −g, OPE prefactor U². -/
def physicalJump(L g U V:ℝ):ℝ:= -g/(8*π^2*L)*U^2*raised U V
lemma source_prefactor{L:ℝ}(hL:0<L)(g:ℝ): -g*L^5*(1/(2*π^2*L^3))^2*(π^2/2)= -g/(8*π^2*L):=by field_simp [hL.ne',pi_ne_zero] <;>ring

theorem actual_physical_limit(L g s:ℝ)(hL:0<L):Tendsto (fun t=>t^5*physicalJump L g (Ucurve s t) (Vcurve s t)) (𝓝[>] 0) (𝓝 (-6*g/L*s^6*(1-s)^2)):=by
 have C:Continuous (fun t:ℝ=> -g/(8*π^2*L)*(Ucurve s t)^2):=by unfold Ucurve;fun_prop
 have H:=((C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).mul (actual_bulkpoint_limit s)
 have A:(-g/(8*π^2*L)*(Ucurve s 0)^2)*(48*π^2*s^2*(1-s)^2)= -6*g/L*s^6*(1-s)^2:=by
  unfold Ucurve;norm_num;field_simp [hL.ne',pi_ne_zero] <;>ring
 rw [A] at H;apply H.congr';filter_upwards [] with t;unfold physicalJump;ring
#print axioms exact_real_sheets
#print axioms actual_raised
#print axioms actual_bulkpoint_limit
#print axioms actual_physical_limit
end AdS5CFT4.Protected.BulkPointDContact
