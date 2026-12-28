import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
/-! Original Lorentz Kasner-AdS5 chart for t,z>0:
L²/z²[-dt²+Σ t^(2p_i) dx_i²+dz²]. The radial/time orthonormal
frame coefficients are differentiated as actual ordinary functions.
Source for selected spacetime: Engelhardt--Hertog--Horowitz,
arXiv:1404.2309v3 Eqs.(1),(2). No cosmological evolution problem.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real
open scoped BigOperators
abbrev I:=Option (Option (Fin 3))
abbrev r:I:=none
abbrev τ:I:=some none
abbrev space(i:Fin 3):I:=some (some i)
def sign:I→ℝ
 | some none => -1
 | _ => 1
def expScale(p:Fin 3→ℝ)(t:ℝ):I→ℝ
 | some (some i) => exp (p i*log t)
 | _ => 1
def scale(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a:I):ℝ:=L/z*expScale p t a
def frame(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a:I):ℝ:=1/scale L p t z a
def expWeight(p:Fin 3→ℝ):I→ℝ
 | some (some i) => p i
 | _ => 0
def metric(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b:I):ℝ:=if a=b then sign a*scale L p t z a^2 else 0
theorem expScale_pos(p:Fin 3→ℝ)(t:ℝ)(a:I):0<expScale p t a:=by
  cases a with
  | none=>simp [expScale]
  | some a=>cases a <;>simp [expScale] <;>positivity
theorem scale_pos {L z:ℝ}(lp:0<L)(zp:0<z)(p:Fin 3→ℝ)(t:ℝ)(a:I):0<scale L p t z a:=by
  unfold scale;positivity [expScale_pos p t a]
theorem actual_metric_frame {L z:ℝ}(lp:0<L)(zp:0<z)(p:Fin 3→ℝ)(t:ℝ)(a b:I):
    frame L p t z a*metric L p t z a b*frame L p t z b=if a=b then sign a else 0:=by
  unfold frame metric
  split_ifs with h
  · subst b;field_simp [(scale_pos lp zp p t a).ne']
  · ring
theorem actual_Kasner_slot {L t z:ℝ}(tp:0<t)(p:Fin 3→ℝ)(i:Fin 3):
    metric L p t z (space i) (space i)=L^2/z^2*t^(2*p i):=by
  simp [metric,sign,scale,expScale,space,Real.rpow_def_of_pos tp,div_pow,←exp_natCast_mul]
  norm_num
  rw [mul_pow,←exp_natCast_mul,div_pow]
  norm_num
  congr 1 <;>ring <;>simp
theorem expScale_jet {t:ℝ}(tp:0<t)(p:Fin 3→ℝ)(a:I):
    HasDerivAt (fun u=>expScale p u a) (expScale p t a*expWeight p a/t) t:=by
  cases a with
  | none=>simpa [expScale,expWeight] using hasDerivAt_const t (1:ℝ)
  | some a=>cases a with
    | none=>simpa [expScale,expWeight] using hasDerivAt_const t (1:ℝ)
    | some i=>
      unfold expScale expWeight
      apply (((Real.hasDerivAt_log tp.ne').const_mul (p i)).exp).congr_deriv
      ring
theorem frame_time_jet {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z)(p:Fin 3→ℝ)(a:I):
    HasDerivAt (fun u=>frame L p u z a) (-(expWeight p a/t)*frame L p t z a) t:=by
  have D:=((expScale_jet tp p a).const_mul (L/z))
  unfold frame scale
  apply ((hasDerivAt_const t (1:ℝ)).div D (by positivity [expScale_pos p t a])).congr_deriv
  field_simp [lp.ne',tp.ne',zp.ne',(expScale_pos p t a).ne'] <;>ring
theorem frame_radial_jet {L z:ℝ}(lp:0<L)(zp:0<z)(p:Fin 3→ℝ)(t:ℝ)(a:I):
    HasDerivAt (fun u=>frame L p t u a) (frame L p t z a/z) z:=by
  have D:=(((hasDerivAt_const z L).div (hasDerivAt_id' z) zp.ne').mul_const (expScale p t a))
  change HasDerivAt (fun y=>L/y*expScale p t a) ((0*z-L*1)/z^2*expScale p t a) z at D
  unfold frame scale
  apply ((hasDerivAt_const z (1:ℝ)).div D (by positivity [expScale_pos p t a])).congr_deriv
  field_simp [lp.ne',zp.ne',(expScale_pos p t a).ne'] <;>ring
def coordinateBracket(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b c:I):ℝ:=
    (if b=c then frame L p t z a*
      (if a=r then deriv (fun u=>frame L p t u b) z else if a=τ then deriv (fun u=>frame L p u z b) t else 0) else 0)-
    (if a=c then frame L p t z b*
      (if b=r then deriv (fun u=>frame L p t u a) z else if b=τ then deriv (fun u=>frame L p u z a) t else 0) else 0)
def q(L:ℝ):ℝ:=1/L
def rho(L t z:ℝ):ℝ:=z/(L*t)
def P(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(i:Fin 3):ℝ:=p i*rho L t z
def br(q:ℝ)(P:Fin 3→ℝ)(a b c:I):ℝ:=
    (if a=r ∧ b=c then q else 0)-(if b=r ∧ a=c then q else 0)-
    (if a=τ ∧ b=c then (match b with | some (some i)=>P i | _=>0) else 0)+
    (if b=τ ∧ a=c then (match a with | some (some i)=>P i | _=>0) else 0)
theorem original_bracket {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z)(p:Fin 3→ℝ)(a b c:I):
    coordinateBracket L p t z a b c=frame L p t z c*br (q L) (P L p t z) a b c:=by
  unfold coordinateBracket
  simp_rw [(frame_time_jet lp tp zp p _).deriv,(frame_radial_jet lp zp p t _).deriv]
  cases a <;>cases b <;>cases c <;>simp [br,frame,scale,q,P,rho,expScale,expWeight]
  all_goals try (rename_i a b c;cases a <;> cases b <;> cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [br,frame,scale,q,P,rho,expScale,expWeight]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>field_simp [lp.ne',tp.ne',zp.ne'] <;>ring <;>simp
#print axioms actual_metric_frame
#print axioms actual_Kasner_slot
#print axioms original_bracket
end AdS5CFT4.Gauge.Kasner
