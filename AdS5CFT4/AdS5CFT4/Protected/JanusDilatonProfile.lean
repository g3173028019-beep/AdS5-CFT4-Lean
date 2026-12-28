import AdS5CFT4.Protected.JanusDilatonTurning
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A regular two-arm Janus chart. Write y=y0−x² at the simple turning
root y0∈[1,4/3). The factorization F(y)=(y0−y)Q(y) removes the
turning-point square-root singularity; x crosses the throat smoothly.
The proper radial lapse and conserved dilaton momentum are literal
smooth functions on the open interval, including x=0. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus
open Real Set Filter
open scoped Topology
structure Branch where
  y0:ℝ
  lo:1≤y0
  hi:y0<4/3
  c:ℝ
  charge:c^2/24=rootParam y0
namespace Branch
theorem y0_pos(B:Branch):0<B.y0:=by linarith [B.lo]
def radius(B:Branch):ℝ:=sqrt B.y0
theorem radius_pos(B:Branch):0<B.radius:=sqrt_pos_of_pos B.y0_pos
theorem radius_sq(B:Branch):B.radius^2=B.y0:=sq_sqrt B.y0_pos.le
def domain(B:Branch):Set ℝ:=Ioo (-B.radius) B.radius
def closedDomain(B:Branch):Set ℝ:=Icc (-B.radius) B.radius
theorem zero_inside(B:Branch):(0:ℝ)∈B.domain:=⟨neg_neg_of_pos B.radius_pos,B.radius_pos⟩
def y(B:Branch)(x:ℝ):ℝ:=B.y0-x^2
theorem interior_y(B:Branch){x:ℝ}(h:x∈B.domain):0<B.y x∧B.y x≤B.y0:=by
  have H:|x|<B.radius:=abs_lt.mpr h
  have E:x^2<B.radius^2:=by
    rw [←sq_abs x]
    exact pow_lt_pow_left₀ H (abs_nonneg x) (by norm_num)
  rw [B.radius_sq] at E
  unfold y;constructor <;>nlinarith
theorem closed_y(B:Branch){x:ℝ}(h:x∈B.closedDomain):0≤B.y x∧B.y x≤B.y0:=by
  have H:|x|≤B.radius:=abs_le.mpr h
  have E:x^2≤B.radius^2:=by rw [←sq_abs x];exact pow_le_pow_left₀ (abs_nonneg x) H 2
  rw [B.radius_sq] at E
  unfold y;constructor <;>nlinarith
def Q(B:Branch)(x:ℝ):ℝ:=quotient B.y0 (B.y x)
theorem positive_Q(B:Branch){x:ℝ}(h:x∈B.closedDomain):0<B.Q x∧B.Q x≤1:=by
  obtain ⟨a,b⟩:=B.closed_y h
  exact regular_quotient B.lo B.hi a b
theorem inner_to_closed(B:Branch){x:ℝ}(h:x∈B.domain):x∈B.closedDomain:=⟨h.1.le,h.2.le⟩
def lapse(B:Branch)(x:ℝ):ℝ:=1/(B.y x*sqrt (B.Q x))
def scalarSlope(B:Branch)(x:ℝ):ℝ:=B.c*B.y x/sqrt (B.Q x)
def warp(B:Branch)(x:ℝ):ℝ:= -log (B.y x)/2
def rate(B:Branch)(x:ℝ):ℝ:=B.y x*sqrt (B.Q x)
def speedA(B:Branch)(x:ℝ):ℝ:=x*sqrt (B.Q x)
def speedP(B:Branch)(x:ℝ):ℝ:=B.c*(B.y x)^2
theorem lapse_pos(B:Branch){x:ℝ}(h:x∈B.domain):0<B.lapse x:=by
  unfold lapse
  exact one_div_pos.mpr (mul_pos (B.interior_y h).1 (sqrt_pos_of_pos (B.positive_Q (B.inner_to_closed h)).1))
theorem rate_pos(B:Branch){x:ℝ}(h:x∈B.domain):0<B.rate x:=by
  unfold rate
  exact mul_pos (B.interior_y h).1 (sqrt_pos_of_pos (B.positive_Q (B.inner_to_closed h)).1)
theorem reciprocal_rate(B:Branch)(x:ℝ): (B.lapse x)⁻¹=B.rate x:=by simp [lapse,rate]
theorem y_deriv(B:Branch)(x:ℝ):HasDerivAt B.y (-2*x) x:=by
  unfold y
  convert (hasDerivAt_const x B.y0).fun_sub (hasDerivAt_pow 2 x) using 1 <;>norm_num <;>ring
def qprime(B:Branch)(y:ℝ):ℝ:= -rootParam B.y0*(B.y0^2+2*B.y0*y+3*y^2)
lemma quotient_deriv(B:Branch)(y:ℝ):HasDerivAt (quotient B.y0) (B.qprime y) y:=by
  unfold quotient qprime
  have H:=((hasDerivAt_id' y).const_mul (B.y0^2))
  have J:=((hasDerivAt_pow 2 y).const_mul B.y0)
  have K:=((hasDerivAt_pow 3 y))
  convert (hasDerivAt_const y (1:ℝ)).fun_sub
    ((((H.fun_add J).fun_add K).const_add (B.y0^3)).const_mul (rootParam B.y0)) using 1
  · funext t;simp <;>ring_nf <;>simp
  · norm_num <;>ring_nf <;>simp
lemma Q_deriv(B:Branch)(x:ℝ):HasDerivAt B.Q (-2*x*B.qprime (B.y x)) x:=by
  convert (B.quotient_deriv (B.y x)).comp x (B.y_deriv x) using 1 <;>first | rfl | ring
lemma warp_jet(B:Branch){x:ℝ}(h:x∈B.domain):
    HasDerivAt B.warp (x/B.y x) x:=by
  unfold warp
  convert ((B.y_deriv x).log (B.interior_y h).1.ne').neg.div_const 2 using 1 <;>ring
theorem exp_warp(B:Branch){x:ℝ}(h:x∈B.domain):
    exp (-2*B.warp x)=B.y x:=by
  unfold warp
  rw [show -2*(-log (B.y x)/2)=log (B.y x) by ring,exp_log (B.interior_y h).1]
theorem actual_first_speed(B:Branch){x:ℝ}(h:x∈B.domain):
    deriv B.warp x*B.rate x=B.speedA x:=by
  rw [(B.warp_jet h).deriv]
  unfold rate speedA
  field_simp [(B.interior_y h).1.ne'] <;>ring
theorem scalar_speed(B:Branch){x:ℝ}(h:x∈B.domain):
    B.scalarSlope x*B.rate x=B.speedP x:=by
  unfold scalarSlope rate speedP
  field_simp [(sqrt_pos_of_pos (B.positive_Q (B.inner_to_closed h)).1).ne'] <;>ring
theorem constraint(B:Branch){x:ℝ}(h:x∈B.domain):
    (B.speedA x)^2=1-B.y x+(B.speedP x)^2/24:=by
  unfold speedA speedP
  rw [mul_pow,sq_sqrt (B.positive_Q (B.inner_to_closed h)).1.le]
  have E:=factor_for_root B.y0_pos (B.y x)
  unfold Q
  have F:B.y0-B.y x=x^2:=by unfold y;ring
  rw [F] at E
  rw [←E]
  unfold firstIntegral
  rw [←B.charge]
  ring
lemma speedA_jet(B:Branch){x:ℝ}(h:x∈B.domain):
    HasDerivAt B.speedA (sqrt (B.Q x)-x^2*B.qprime (B.y x)/sqrt (B.Q x)) x:=by
  have Q:0<B.Q x:=(B.positive_Q (B.inner_to_closed h)).1
  unfold speedA
  convert (hasDerivAt_id' x).fun_mul ((B.Q_deriv x).sqrt Q.ne') using 1
  field_simp [(sqrt_pos_of_pos Q).ne']
  ring
theorem actual_second_speed(B:Branch){x:ℝ}(h:x∈B.domain):
    deriv B.speedA x*B.rate x=B.y x-(B.speedP x)^2/6:=by
  rw [(B.speedA_jet h).deriv]
  unfold rate speedP
  have Q:0<B.Q x:=(B.positive_Q (B.inner_to_closed h)).1
  have S:=sqrt_pos_of_pos Q
  field_simp [S.ne']
  rw [sq_sqrt Q.le]
  unfold Branch.Q quotient qprime
  have F:x^2=B.y0-B.y x:=by unfold y;ring
  rw [F]
  have C:B.c^2=24*rootParam B.y0:=by linarith [B.charge]
  rw [C]
  unfold rootParam
  field_simp [B.y0_pos.ne']
  ring
lemma speedP_jet(B:Branch)(x:ℝ):HasDerivAt B.speedP (-4*B.c*x*B.y x) x:=by
  unfold speedP
  convert ((B.y_deriv x).pow 2).const_mul B.c using 1 <;>simp <;>ring
theorem original_scalar_eq(B:Branch)(x:ℝ):
    deriv B.speedP x*B.rate x+4*B.speedA x*B.speedP x=0:=by
  rw [(B.speedP_jet x).deriv]
  unfold rate speedA speedP
  ring
end Branch
#print axioms Branch.constraint
#print axioms Branch.actual_second_speed
#print axioms Branch.original_scalar_eq
end AdS5CFT4.Protected.DilatonJanus
