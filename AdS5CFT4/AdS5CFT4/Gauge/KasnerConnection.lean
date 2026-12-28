import AdS5CFT4.Gauge.KasnerFrame
/-! The original orthonormal Levi-Civita connection from the measured
frame brackets (Koszul). Actual ordinary directional derivatives of
every nonconstant connection coefficient are then obtained from p_i z/(Lt).
This does not postulate the Einstein or Weyl tensor. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real
open scoped BigOperators
def koszul(q:ℝ)(P:Fin 3→ℝ)(a b c:I):ℝ:=
  sign c*(sign c*br q P a b c-sign a*br q P b c a+sign b*br q P c a b)/2
def omega(q:ℝ)(P:Fin 3→ℝ):I→I→I→ℝ
  | some none, none, some none=> -q
  | some none, some none, none=> -q
  | some (some i),none,some (some j)=>if i=j then -q else 0
  | some (some i),some none,some (some j)=>if i=j then P i else 0
  | some (some i),some (some j),none=>if i=j then q else 0
  | some (some i),some (some j),some none=>if i=j then P i else 0
  | _,_,_=>0
theorem actual_koszul(q:ℝ)(P:Fin 3→ℝ)(a b c:I):
    koszul q P a b c=omega q P a b c:=by
  cases a <;>cases b <;>cases c <;>simp [koszul,br,omega,sign,r,τ]
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [koszul,br,omega,sign,r,τ]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>ring
theorem actual_metric_compat(q:ℝ)(P:Fin 3→ℝ)(a b c:I):
    sign c*omega q P a b c+sign b*omega q P a c b=0:=by
  cases a <;>cases b <;>cases c <;>simp [omega,sign]
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [omega,sign]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>ring
theorem actual_torsion(q:ℝ)(P:Fin 3→ℝ)(a b c:I):
    omega q P a b c-omega q P b a c=br q P a b c:=by
  cases a <;>cases b <;>cases c <;>simp [omega,br,r,τ]
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [omega,br,r,τ]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>ring
def Pder(q ρ:ℝ)(Ps:Fin 3→ℝ)(a:I):Fin 3→ℝ:=
  match a with
  | none=>fun i=>q*Ps i
  | some none=>fun i=> -ρ*Ps i
  | _=>0
theorem Ptime {L t z:ℝ}(lp:0<L)(tp:0<t)(p:Fin 3→ℝ)(i:Fin 3):
    HasDerivAt (fun u=>P L p u z i) (-(P L p t z i)/t) t:=by
  unfold P rho
  apply (((hasDerivAt_const t z).div ((hasDerivAt_id' t).const_mul L) (by positivity)).const_mul (p i)).congr_deriv
  field_simp [lp.ne',tp.ne'] <;>ring
theorem Pradial {L t z:ℝ}(lp:0<L)(tp:0<t)(p:Fin 3→ℝ)(i:Fin 3):
    HasDerivAt (fun u=>P L p t u i) (p i/(L*t)) z:=by
  unfold P rho
  apply (((hasDerivAt_id' z).div_const (L*t)).const_mul (p i)).congr_deriv
  ring
def connectionTime(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b c:I):ℝ:=
  deriv (fun u=>omega (q L) (P L p u z) a b c) t
def connectionRadial(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b c:I):ℝ:=
  deriv (fun u=>omega (q L) (P L p t u) a b c) z
theorem measured_time {L t z:ℝ}(lp:0<L)(tp:0<t)(p:Fin 3→ℝ)(a b c:I):
    connectionTime L p t z a b c=omega 0 (fun i=> -P L p t z i/t) a b c:=by
  unfold connectionTime
  cases a <;>cases b <;>cases c <;>simp [omega]
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [omega]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals try simp_all
  all_goals (try simp [(Ptime lp tp p _).deriv])
theorem measured_radial {L t z:ℝ}(lp:0<L)(tp:0<t)(p:Fin 3→ℝ)(a b c:I):
    connectionRadial L p t z a b c=omega 0 (fun i=>p i/(L*t)) a b c:=by
  unfold connectionRadial
  cases a <;>cases b <;>cases c <;>simp [omega]
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [omega]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals try simp_all
  all_goals (try simp [(Pradial lp tp p _).deriv])
def directional(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b c d:I):ℝ:=
  frame L p t z a*(if a=r then connectionRadial L p t z b c d
    else if a=τ then connectionTime L p t z b c d else 0)
theorem actual_directional {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z)(p:Fin 3→ℝ)(a b c d:I):
    directional L p t z a b c d=omega 0 (Pder (q L) (rho L t z) (P L p t z) a) b c d:=by
  unfold directional
  rw [measured_radial lp tp,measured_time lp tp]
  cases a <;>cases b <;>cases c <;>cases d <;>simp [omega,Pder,frame,scale,r,τ,expScale,q,P,rho]
  all_goals try (rename_i a b c d;cases a <;>cases b <;>cases c <;>cases d)
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [omega,Pder,frame,scale,r,τ,expScale,q,P,rho]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>field_simp [lp.ne',tp.ne',zp.ne'] <;>ring <;>simp
#print axioms actual_koszul
#print axioms actual_torsion
#print axioms actual_directional
end AdS5CFT4.Gauge.Kasner
