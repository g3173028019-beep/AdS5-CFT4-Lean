import AdS5CFT4.Moduli.TrailingStringEF
import AdS5CFT4.Moduli.RetardedRadiation
/-! Drag from regularity at two actual horizons, rather than choosing
a sign by inspection. Every stationary timelike graph with conserved
canonical momentum and finite slope at both the *background* future
horizon and the moving worldsheet Killing horizon has the same drag.
This does not assume the exact explicit profile used for existence. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing
open Matrix Real Black
def c(β:ℝ):ℝ:=sqrt (1-β^2)
def rs(H β:ℝ):ℝ:=H/sqrt (c β)
def drag(T L H β:ℝ):ℝ:= -T*(β*H^2/(L^2*c β))
theorem c_pos {β:ℝ}(speed:β^2<1):0<c β:=sqrt_pos_of_pos (by linarith)
theorem c_sq {β:ℝ}(speed:β^2<1):c β^2=1-β^2:=sq_sqrt (by linarith)
theorem rs_pos {H β:ℝ}(hH:0<H)(speed:β^2<1):0<rs H β:=by unfold rs;positivity [c_pos speed]
theorem rs_sq {H β:ℝ}(speed:β^2<1):rs H β^2=H^2/c β:=by rw [rs,div_pow,sq_sqrt (c_pos speed).le]
theorem horizon_location {L H β:ℝ}(hL:0<L)(hH:0<H)(speed:β^2<1):
    lapse L H (rs H β)=B L (rs H β)*β^2:=by
  have z:1-β^2=c β^2:=(c_sq speed).symm
  have cp:0<c β:=c_pos speed
  unfold lapse B;rw [rs_sq speed];field_simp;rw [c_sq speed];ring
theorem inside_H {H β:ℝ}(hH:0<H)(speed:β^2<1):H≤rs H β:=by
  have c1:c β≤1:=by nlinarith [c_sq speed,c_pos speed,sq_nonneg β]
  unfold rs;apply (le_div_iff₀ (sqrt_pos_of_pos (c_pos speed))).mpr
  have a: sqrt (c β)≤1:=by simpa using sqrt_le_sqrt c1
  nlinarith
theorem conjugate_flux {L H β sH sS J:ℝ}(hL:0<L)(hH:0<H)(speed:β^2<1)
    (regH:0<radicand L H H β sH)(regS:0<radicand L H (rs H β) β sS)
    (background:J=momentum L H H β sH)(world:J=momentum L H (rs H β) β sS):
    J=β*H^2/(L^2*c β):=by
  let R:=rs H β;let b:=B L R
  have bp:0<b:=by dsimp [b,B,R];positivity [rs_pos hH speed]
  have h0:lapse L H H=0:=by unfold lapse;field_simp <;> ring
  have atH:J=B L H*β/sqrt (radicand L H H β sH):=by rw [background,momentum,h0];ring
  by_cases zero:β=0
  · simp [zero] at atH ⊢;exact atH
  have jpos:0<J/β:=by rw [atH,div_div,show B L H*β/(sqrt (radicand L H H β sH)*β)=B L H/sqrt (radicand L H H β sH) by field_simp];unfold B;positivity
  have hS:lapse L H R=b*β^2:=horizon_location hL hH speed
  have det:radicand L H R β sS=(1+b*β*sS)^2:=by unfold radicand;rw [hS];change 1+2*b*β*sS+b*(b*β^2)*sS^2=_;ring
  have n:b*β+b*lapse L H R*sS=b*β*(1+b*β*sS):=by rw [hS];ring
  have pm:J*(sqrt (radicand L H R β sS))=b*β*(1+b*β*sS):=by
    apply (eq_div_iff (sqrt_pos_of_pos regS).ne').mp;rw [world,momentum];change (b*β+b*lapse L H R*sS)/_=_;rw [n]
  change 0<radicand L H R β sS at regS
  have ss:=congrArg (·^2) pm
  simp only [mul_pow,sq_sqrt regS.le,←det] at ss
  have e:J^2=b^2*β^2:=mul_right_cancel₀ regS.ne' ss
  have jr:J/β=b:=by
    apply (sq_eq_sq₀ jpos.le bp.le).mp;rw [div_pow,e];field_simp
  rw [(div_eq_iff zero).mp jr];dsimp [b,B,R];rw [rs_sq speed];ring
theorem physical_drag {gs α L r H β:ℝ}{N:ℕ}(hg:0<gs)(hr:0<r)(hα:0<α)(hL:0<L)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N):
    drag (stringTension α) L H β= -(Real.pi/2)*sqrt (4*Real.pi*gs*N)*(hawkingT L H)^2*β/c β:=by
  have d:=RetardedString.string_coefficient hg hr hα hL flux
  rw [drag,hawkingT];rw [show sqrt (4*Real.pi*gs*N)=(stringTension α*L^2)*(2*Real.pi) by rw [d];field_simp]
  by_cases h:c β=0
  · simp [h]
  · field_simp [h,hL.ne',Real.pi_ne_zero] <;> ring
#print axioms horizon_location
#print axioms conjugate_flux
#print axioms physical_drag
end AdS5CFT4.Moduli.Trailing
