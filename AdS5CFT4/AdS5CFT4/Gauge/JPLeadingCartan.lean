import AdS5CFT4.Gauge.JPLeadingProfile
import AdS5CFT4.Localization.BlackStringCartan
/-! Real Lorentzian frame of the frozen leading FG metric, with radial
coordinate x and radial coframe dx/(4x). Reuse the mathematical
diagonal tensor notation from BlackStringCartan but derive the
Lorentzian connection and curvature with one negative frame sign.
No curvature-invariant polynomial from the JP paper is stipulated. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real Finset
open scoped BigOperators
abbrev I:=Option (Fin 4)
def eta:Fin 4→ℝ:=fun i=>if i=0 then -1 else 1
def sign:I→ℝ
 | none=>1
 | some i=>eta i
def coframe(s x:ℝ):I→ℝ
 | none=>1/(4*x)
 | some i=>frameScale s x i
def metric(s x:ℝ)(a c:I):ℝ:=if a=c then sign a*coframe s x a^2 else 0
def invFrame(s x:ℝ)(a:I):ℝ:=1/coframe s x a
theorem frame_inv {s x:ℝ}(xp:0<x)(a b:I):
    invFrame s x a*metric s x a b*invFrame s x b=if a=b then sign a else 0:=by
  unfold invFrame metric
  split_ifs with h
  · subst b
    cases a <;>simp [coframe] <;>field_simp [xp.ne',(frameScale_pos s x _).ne']
  · ring
theorem true_radial_bracket {s x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4):
    4*x*deriv (fun y=>invFrame s y (some i)) x*coframe s x (some i)= -H s x i:=by
  simp only [invFrame,coframe,one_div]
  have D:HasDerivAt (fun y=>(frameScale s y i)⁻¹) (-(frameScale s x i*H s x i/(4*x))/frameScale s x i^2) x := (actual_frame_jet xp x1 i).inv (frameScale_pos s x i).ne'
  rw [D.deriv]
  field_simp [xp.ne',(frameScale_pos s x i).ne']
  <;>ring
def omega(q:Rates):I→I→I→ℝ
  | some i,none,some j=>if i=j then q i else 0
  | some i,some j,none=>if i=j then -eta i*q i else 0
  | _,_,_=>0
def bracket:=AdS5CFT4.Localization.BlackStringCartan.bracket
theorem metric_connection(q:Rates)(a b c:I):
    sign c*omega q a b c+sign b*omega q a c b=0:=by
  cases a <;>cases b <;>cases c <;>simp [omega,sign] <;>split_ifs <;>simp_all <;>ring
theorem torsion(q:Rates)(a b c:I):omega q a b c-omega q b a c=bracket q a b c:=by
  cases a <;>cases b <;>cases c <;>simp [omega,bracket,AdS5CFT4.Localization.BlackStringCartan.bracket] <;>split_ifs <;>simp_all
def curv(q dq:Rates)(a b c d:I):ℝ:=sign c*((if a=none then omega dq b d c else 0)-(if b=none then omega dq a d c else 0)+
    ∑j:I,(omega q b d j*omega q a j c-omega q a d j*omega q b j c-bracket q a b j*omega q j d c))
def sectionK:=AdS5CFT4.Localization.BlackStringCartan.sectionK
def diagCurv(q dq:Rates)(a b c d:I):ℝ:=sign a*sign b*
  AdS5CFT4.Localization.BlackStringCartan.diagonal (sectionK q dq) a b c d
theorem eta_sq(i:Fin 4):eta i*eta i=1:=by unfold eta;split_ifs <;>norm_num
theorem sign_sq(i:I):sign i*sign i=1:=by cases i <;>simp [sign,eta_sq]
theorem actual_lorentzian_curvature(q dq:Rates)(a b c d:I):curv q dq a b c d=diagCurv q dq a b c d:=by
  cases a <;>cases b <;>cases c <;>cases d
  all_goals simp [curv,diagCurv,sectionK,AdS5CFT4.Localization.BlackStringCartan.sectionK,
    AdS5CFT4.Localization.BlackStringCartan.diagonal,Fintype.sum_option,omega,bracket,
    AdS5CFT4.Localization.BlackStringCartan.bracket,mul_ite,ite_mul,sum_sub_distrib,sum_add_distrib,ite_neg,ite_and,eq_comm,sign]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>try ring
  all_goals try ring_nf
  all_goals simp [eta_sq,←pow_two,eta] <;>try split_ifs <;>norm_num <;>ring
/-- The curvature expression really uses the normalized derivative
along the radial coordinate x, not a formal independent Hdot. -/
theorem actual_radial_DH {s x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4):
    4*x*deriv (fun y=>H s y i) x=DH s x i:=by
  rw [(actual_H_jet xp x1 i).deriv]
  field_simp [xp.ne']
def actualRiemann(s x:ℝ)(a b c d:I):ℝ:=
  curv (H s x) (fun i=>4*x*deriv (fun y=>H s y i) x) a b c d
theorem metric_riemann {s x:ℝ}(xp:0<x)(x1:x<1)(a b c d:I):
    actualRiemann s x a b c d=diagCurv (H s x) (DH s x) a b c d:=by
  unfold actualRiemann
  simp_rw [actual_radial_DH xp x1,actual_lorentzian_curvature]
#print axioms true_radial_bracket
#print axioms metric_riemann
end AdS5CFT4.Gauge.JP
