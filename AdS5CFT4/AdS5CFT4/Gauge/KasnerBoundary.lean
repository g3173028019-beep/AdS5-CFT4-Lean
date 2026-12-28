import AdS5CFT4.Gauge.KasnerEinstein
/-! The actual four-dimensional boundary Kasner metric, calculated
independently with a flat spectator direction only for the common
orthonormal-index bookkeeping. All radial connection/derivative
coefficients of this boundary computation are zero. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real Finset
open scoped BigOperators
def boundaryMetric(p:Fin 3→ℝ)(t:ℝ)(a b:I):ℝ:=metric 1 p t 1 a b
def bframe(p:Fin 3→ℝ)(t:ℝ)(a:I):ℝ:=frame 1 p t 1 a
def bP(p:Fin 3→ℝ)(t:ℝ)(i:Fin 3):ℝ:=p i/t
def boundaryBracket(p:Fin 3→ℝ)(t:ℝ)(a b c:I):ℝ:=
    (if a=τ ∧ b=c then bframe p t a*deriv (fun u=>bframe p u b) t else 0)-
    (if b=τ ∧ a=c then bframe p t b*deriv (fun u=>bframe p u a) t else 0)
theorem measured_boundary_bracket {t:ℝ}(tp:0<t)(p:Fin 3→ℝ)(a b c:I):
    boundaryBracket p t a b c=bframe p t c*br 0 (bP p t) a b c:=by
  unfold boundaryBracket bframe
  simp_rw [(frame_time_jet (L:=1) (z:=1) (by norm_num) tp (by norm_num) p _).deriv]
  cases a <;>cases b <;>cases c <;>simp [br,bP,frame,scale,q,expScale,expWeight,r,τ]
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [br,bP,frame,scale,q,expScale,expWeight,r,τ]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>ring <;>simp
def bDir(p:Fin 3→ℝ)(t:ℝ)(a b c d:I):ℝ:=
    if a=τ then deriv (fun u=>omega 0 (bP p u) b c d) t else 0
theorem bPjet {t:ℝ}(tp:0<t)(p:Fin 3→ℝ)(i:Fin 3):
    HasDerivAt (fun u=>bP p u i) (-bP p t i/t) t:=by
  unfold bP
  apply ((hasDerivAt_const t (p i)).div (hasDerivAt_id' t) tp.ne').congr_deriv
  field_simp [tp.ne'] <;>ring
theorem actual_boundary_directional {t:ℝ}(tp:0<t)(p:Fin 3→ℝ)(a b c d:I):
    bDir p t a b c d=omega 0 (Pder 0 (1/t) (bP p t) a) b c d:=by
  unfold bDir
  cases a <;>cases b <;>cases c <;>cases d <;>simp [omega,Pder,τ]
  all_goals try (rename_i a b c d;cases a <;>cases b <;>cases c <;>cases d)
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [omega,Pder,τ]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals simp_all
  all_goals try rw [(bPjet tp p _).deriv]
  all_goals ring
def boundaryCurv(p:Fin 3→ℝ)(t:ℝ)(a b c d:I):ℝ:=
  sign c*(bDir p t a b d c-bDir p t b a d c+
  ∑m:I,(omega 0 (bP p t) b d m*omega 0 (bP p t) a m c-
      omega 0 (bP p t) a d m*omega 0 (bP p t) b m c-
      br 0 (bP p t) a b m*omega 0 (bP p t) m d c))
theorem original_boundary_curvature {t:ℝ}(tp:0<t)(p:Fin 3→ℝ)(a b c d:I):
    boundaryCurv p t a b c d=lowered 0 (1/t) (bP p t) a b c d:=by
  unfold boundaryCurv lowered curv
  rw [actual_boundary_directional tp,actual_boundary_directional tp]
  simp_rw [actual_sparse_br]
theorem original_boundary_Ricci {t:ℝ}(tp:0<t){p:Fin 3→ℝ}(h:Condition p)(a b:I):
    (∑c:I,sign c*boundaryCurv p t c a c b)=0:=by
  simp_rw [original_boundary_curvature tp]
  change ric 0 (1/t) (bP p t) a b=0
  have P:bP p t=(fun i=>p i*(1/t)):=by funext i;unfold bP;ring
  rw [P,vacuum_ricci h];split_ifs <;>norm_num
theorem no_spectator_curvature {t:ℝ}(tp:0<t)(p:Fin 3→ℝ)(a b c:I):
    boundaryCurv p t r a b c=0 ∧ boundaryCurv p t a b r c=0:=by
  simp_rw [original_boundary_curvature tp,actual_full_curvature]
  constructor
  · cases a <;>simp [diagCurv,sectional,extra,r]
  · by_cases h:a=r
    · subst a;cases b <;>simp [diagCurv,sectional,extra,r]
    · by_cases E:b=r
      · subst b;cases a <;>simp_all [diagCurv,sectional,extra,r]
      · simp [diagCurv,sectional,extra,h,E]
#print axioms original_boundary_Ricci
#print axioms no_spectator_curvature
end AdS5CFT4.Gauge.Kasner
