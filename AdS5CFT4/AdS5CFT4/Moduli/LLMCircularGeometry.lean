import AdS5CFT4.Moduli.LLMGreenKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Circular black LLM droplet: regular bulk warp factors reconstructed
from z and the signed polar one-form Vφ. The origin of the two round
three-spheres is kept separate. The full angular integral feeding
these circular expressions is a separate endpoint. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set Filter
open scoped Topology
def A(R r y:ℝ):ℝ:=r^2+y^2+R^2
def B(R r y:ℝ):ℝ:=r^2+y^2-R^2
def disc(R r y:ℝ):ℝ:=sqrt ((B R r y)^2+4*y^2*R^2)
def diskZ(R r y:ℝ):ℝ:=B R r y/(2*disc R r y)
def diskV(R r y:ℝ):ℝ:=(A R r y/disc R r y-1)/2
def hInv(y z:ℝ):ℝ:=2*y/sqrt (1-4*z^2)
def spherePlus(y z:ℝ):ℝ:=y*sqrt ((1+2*z)/(1-2*z))
def sphereMinus(y z:ℝ):ℝ:=y*sqrt ((1-2*z)/(1+2*z))
theorem disc_pos {R y:ℝ}(hR:0<R)(hy:0<y)(r:ℝ):0<disc R r y:=by unfold disc; positivity
theorem dsq {R y:ℝ}(hR:0<R)(hy:0<y)(r:ℝ):
    (disc R r y)^2=(A R r y)^2-(2*r*R)^2 ∧
    (disc R r y)^2-(B R r y)^2=4*y^2*R^2 :=by
  have d:=Real.sq_sqrt (by positivity : 0≤(B R r y)^2+4*y^2*R^2)
  unfold disc;rw [d];unfold A B;constructor <;>ring
theorem disk_range {R y:ℝ}(hR:0<R)(hy:0<y)(r:ℝ):
    -(1/2)<diskZ R r y ∧ diskZ R r y<1/2 :=by
  have S:=disc_pos hR hy r
  have posB:= (sq_lt_sq.mp (show B R r y ^2<disc R r y ^2 by nlinarith [(dsq hR hy r).2,mul_pos (sq_pos_of_pos hy) (sq_pos_of_pos hR)]))
  rw [abs_of_pos S,abs_lt] at posB
  unfold diskZ;constructor
  · apply (lt_div_iff₀ (by positivity)).mpr;linarith [posB.1]
  · apply (div_lt_iff₀ (by positivity)).mpr;linarith [posB.2]
theorem warp_disk {R y:ℝ}(hR:0<R)(hy:0<y)(r:ℝ):
    hInv y (diskZ R r y)=disc R r y/R ∧
    spherePlus y (diskZ R r y)=(disc R r y+B R r y)/(2*R) ∧
    sphereMinus y (diskZ R r y)=(disc R r y-B R r y)/(2*R) :=by
  have T:=disc_pos hR hy r
  have delta:=(dsq hR hy r).2
  have range:=disk_range hR hy r
  have lo:0<1-2*diskZ R r y:=by linarith [range.2]
  have hi:0<1+2*diskZ R r y:=by linarith [range.1]
  have npos:0<disc R r y+B R r y:=by
    have pos:0<1+B R r y/disc R r y:=by convert hi using 1;unfold diskZ;field_simp
    exact (by field_simp at pos;linarith :0<disc R r y+B R r y)
  have mpos:0<disc R r y-B R r y:=by
    have pos:0<1-B R r y/disc R r y:=by convert lo using 1;unfold diskZ;field_simp
    exact (by field_simp at pos;linarith :0<disc R r y-B R r y)
  have p:1+2*diskZ R r y=(disc R r y+B R r y)/disc R r y:=by unfold diskZ;field_simp
  have m:1-2*diskZ R r y=(disc R r y-B R r y)/disc R r y:=by unfold diskZ;field_simp
  have prod:(disc R r y+B R r y)*(disc R r y-B R r y)=(2*R*y)^2:=by nlinarith only [delta]
  have ee:1-4*(diskZ R r y)^2=(2*y*R/disc R r y)^2:=by unfold diskZ;field_simp;nlinarith only [delta]
  have ep:(1+2*diskZ R r y)/(1-2*diskZ R r y)=((disc R r y+B R r y)/(2*R*y))^2:=by
    rw [p,m,div_div_div_cancel_right₀ T.ne',div_pow,←prod];field_simp
  have em:(1-2*diskZ R r y)/(1+2*diskZ R r y)=((disc R r y-B R r y)/(2*R*y))^2:=by
    rw [p,m,div_div_div_cancel_right₀ T.ne',div_pow,←prod];field_simp
  rw [hInv,spherePlus,sphereMinus,ee,ep,em,Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]
  constructor
  · field_simp
  · constructor <;> field_simp
theorem disk_boundary {r R:ℝ}(hR:0<R)(hr:0≤r)(off:r≠R):
    Tendsto (fun y:ℝ↦diskZ R r y) (𝓝[>] 0) (𝓝 (if r<R then -(1/2) else 1/2)):=by
  have n:r^2≠R^2:=fun q↦off ((sq_eq_sq₀ hr hR.le).mp q)
  have d0:disc R r 0=|r^2-R^2|:=by simp [disc,B,Real.sqrt_sq_eq_abs]
  have nz:disc R r 0≠0:=by rw [d0];exact abs_ne_zero.mpr (sub_ne_zero.mpr n)
  have dc:Continuous (disc R r):=by unfold disc B;fun_prop
  have bc:Continuous (B R r):=by unfold B;fun_prop
  have c:ContinuousAt (fun y:ℝ↦diskZ R r y) 0:=(bc.continuousAt).div (continuousAt_const.mul dc.continuousAt) (mul_ne_zero two_ne_zero nz)
  have e:Tendsto (fun y:ℝ↦diskZ R r y) (𝓝[>] 0) (𝓝 (diskZ R r 0)) :=c.tendsto.mono_left nhdsWithin_le_nhds
  rw [show diskZ R r 0=(if r<R then -(1/2) else 1/2) by
    unfold diskZ; rw [d0];simp only [B,zero_pow (by decide:2≠0),add_zero]
    split_ifs with h
    · have l:= (sq_lt_sq₀ hr hR.le).mpr h;rw [abs_of_neg (sub_neg.mpr l)];field_simp <;> ring
    · have l: R<r:=lt_of_le_of_ne (le_of_not_gt h) off.symm;rw [abs_of_pos (sub_pos.mpr ((sq_lt_sq₀ hR.le hr).mpr l))];field_simp
    ] at e
  exact e
end AdS5CFT4.Moduli.LLM
