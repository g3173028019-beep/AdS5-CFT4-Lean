import AdS5CFT4.SUSY.ExchangePoleSubtraction
import AdS5CFT4.SUSY.HahnSupergravityWave

/-! # The original tree-supergravity 8M(s,t) first inverse
All three exchange denominators are removed by exact shifts in one
of the two copies of each Gamma leg. The corresponding two *different*
complex beta densities, their protected O(U) piece and the remaining
real logarithmic integral reconstruct the actual unbounded p contour. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ExchangeLC
open Schwinger Lightcone StrongIntegrated BetaContour AdS4CFT3.MellinContactDoubleFourier

def tree:Amp:=fun p q r↦8*sg p q r
def ext (y:ℝ):=pair (2+p₀) b₀ y*pair p₀ (1-p₀) y
def dQ (V y:ℝ):=powc V (P y-2)*ext y

theorem tree_dom:domain tree:=by
  unfold tree;simpa using linear_domain sg_domain zero_domain 8

theorem shift_down {v:ℂ}(p:0<(v-1).re):Complex.Gamma v=(v-1)*Complex.Gamma (v-1):=by
  convert Complex.Gamma_add_one (v-1) (fun h↦by simp [h] at p) using 1;ring_nf

theorem tree_input (x y:ℝ):
    input tree (y,x)= -(Complex.Gamma (2-P y)*Complex.Gamma (1-P y))*
      ((Complex.Gamma (P x+P y)*Complex.Gamma (2-P x))*
      (Complex.Gamma (P x+P y-1)*Complex.Gamma (1-P x))):=by
  have L (t:ℝ):0<(1-P t).re:=by simp [re_p];norm_num
  have S:0<(P x+P y-1).re:=by simp [Complex.add_re,Complex.sub_re,re_p];norm_num
  let p:=P x;let q:=P y
  have sn:p+q-1≠0:=fun e↦by change 0<(p+q-1).re at S;simp [e] at S
  have n (t:ℝ):1-P t≠0:=fun e↦by simpa [e] using L t
  have g (t:ℝ):Complex.Gamma (2-P t)=(1-P t)*Complex.Gamma (1-P t):=by
    rw [show 2-P t=(1-P t)+1 by ring,Complex.Gamma_add_one _ (n t)]
  have gs:Complex.Gamma (p+q)=(p+q-1)*Complex.Gamma (p+q-1):=shift_down S
  have lr:P (-(x+y))=2-p-q:=by unfold p q;linear_combination constraint x y
  unfold input tree sg;change _=_
  simp only [Prod.snd,Prod.fst,lr,show 2-(2-p-q)=p+q by ring,g]
  change ((1-p)*_*((1-q)*_)*Complex.Gamma (p+q))^2*(8*(1/((2*p-2)*(2*q-2)*(2*(2-p-q)-2))))=_
  rw [show 2*p-2= -2*(1-p) by ring,show 2*q-2= -2*(1-q) by ring,show 2*(2-p-q)-2= -2*(p+q-1) by ring]
  change _= -((1-q)*Complex.Gamma (1-q)*Complex.Gamma (1-q))*
    ((Complex.Gamma (p+q)*((1-p)*Complex.Gamma (1-p)))*(Complex.Gamma (p+q-1)*Complex.Gamma (1-p)))
  rw [gs];field_simp [n x,n y,sn] <;>ring

theorem ext_eq (y:ℝ):ext y=Complex.Gamma (2-P y)*Complex.Gamma (1-P y)*
    (Complex.Gamma (energy y)*Complex.Gamma (P y)):=by
  unfold ext pair energy
  rw [←low,show ((1-p₀:ℝ):ℂ)-freq y=1-P y by unfold P;push_cast;ring,
    show ((2+p₀:ℝ):ℂ)+freq y=2+P y by unfold P;push_cast;ring];change _=_;unfold P;ring

theorem row (R V y:ℝ)(H:1≤R):
    (∫x,input tree (y,x)*powc (exp (-R)) (P x)*powc V (P y-2))=
    -dQ V y*((exp (-R):ℂ)/(energy y-1)+((exp (-2*R)*R:ℝ):ℂ)*avg (energy y) R):=by
  let q:=P y;let A:ℂ:=(p₀:ℂ)+q
  have E: 2≤(energy y).re:=by rw [cre];norm_num
  have a:0<A.re:=by unfold A q;rw [Complex.add_re,Complex.ofReal_re,re_p];norm_num
  have c:0<(A-1).re:=by unfold A q; simp [Complex.sub_re,Complex.add_re,re_p];norm_num
  let B:=fun x:ℝ↦phase x (-R)*(Complex.Gamma (A+freq x)*Complex.Gamma ((b₀:ℂ)-freq x))*
            (Complex.Gamma ((A-1)+freq x)*Complex.Gamma (((b₀-1:ℝ):ℂ)-freq x))
  let C:= -(Complex.Gamma (2-q)*Complex.Gamma (1-q))*powc V (q-2)
  have eq (x:ℝ): input tree (y,x)*powc (exp (-R)) (P x)*powc V (P y-2)=C*((exp (-R*p₀):ℂ)*B x):=by
    rw [tree_input,phaseU];unfold C B A q
    rw [←low,show (p₀:ℂ)+P y+freq x=P x+P y by unfold P;ring,
      show ((p₀:ℂ)+P y-1)+freq x=P x+P y-1 by unfold P;ring,
      show ((b₀-1:ℝ):ℂ)-freq x=1-P x by unfold P;push_cast;ring];ring
  simp_rw [eq];rw [integral_const_mul,integral_const_mul]
  have G:=ComplexBeta.glue4 (A:=A) (B:=b₀) (C:=A-1) (D:=b₀-1) a (by norm_num) c (by norm_num) (-R)
  change (∫x,B x)=_ at G;simp only [Complex.ofReal_sub,Complex.ofReal_one] at G
  have AB:A+(b₀:ℂ)=energy y:=by unfold A q energy;push_cast;ring
  have CD:A-1+((b₀:ℂ)-1)=q:=by unfold A;push_cast;ring
  rw [G,AB,CD]
  have J:=integral_congr_ae (μ:=(volume:Measure ℝ)) (Eventually.of_forall (exact_sub q R))
  rw [integral_const_mul,integral_const_mul,second_integral (z:=2+q) (show 2≤(2+q).re from E) H] at J
  have S:(exp (-2*R):ℂ)*(exp R:ℂ)=(exp (-R):ℂ):=by rw [←Complex.ofReal_mul,←exp_add,show -2*R+R= -R by ring]
  unfold C dQ;rw [ext_eq,Complex.ofReal_mul]
  change _= -(powc V (q-2)*(Complex.Gamma (2-q)*Complex.Gamma (1-q)*(Complex.Gamma (energy y)*Complex.Gamma q)))*
       ((exp (-R):ℂ)/(energy y-1)+(exp (-2*R):ℂ)*(R:ℂ)*avg (energy y) R)
  change (exp (-R*p₀):ℂ)*(∫t,L (A-1) ((b₀:ℂ)-1) t*L b₀ A (t+-R))=
    (exp (-2*R):ℂ)*((exp R:ℂ)/(energy y-1)+(R:ℂ)*avg (energy y) R) at J
  rw [←S];linear_combination -(Complex.Gamma (2-q)*Complex.Gamma (1-q)*powc V (q-2)*
       (Complex.Gamma (energy y)*Complex.Gamma q))*J

#print axioms row
end AdS5CFT4.SUSY.ExchangeLC
