import AdS5CFT4.Perturbative.SL2FullRTTTransfer

/-! Actual full-row exchange relations, derived from the measured
monodromy RTT rather than imposed algebraic Bethe commutators. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix Complex

theorem mono_component {n:ℕ}(s:List (Fin n))(hs:s.Nodup)(u v:ℂ)(a b c d:Fin 2):
    (u-v) • bracket (mono s u a b) (mono s v c d)=
      I • (mono s v c b*mono s u a d-mono s u c b*mono s v a d):=by
  have E:=congrArg (fun M:Both (Op n)=>M (a,c) (b,d)) (actual_monodromy_RTT s hs u v)
  rw [R_left,R_right,lift12_apply,lift12_apply,lift21_apply,lift21_apply] at E
  change (u-v) • (mono s u a b*mono s v c d)+I • (mono s u c b*mono s v a d)=
    (u-v) • (mono s v c d*mono s u a b)+I • (mono s v c b*mono s u a d) at E
  unfold bracket
  rw [smul_sub,smul_sub]
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm (I • (mono s v c b*mono s u a d))]
  exact E

def Arow {n:ℕ}(s:List (Fin n))(u:ℂ):Op n:=mono s u 0 0
def Drow {n:ℕ}(s:List (Fin n))(u:ℂ):Op n:=mono s u 1 1
def Crow {n:ℕ}(s:List (Fin n))(u:ℂ):Op n:=mono s u 1 0

theorem actual_C_exchange {n:ℕ}(s:List (Fin n))(hs:s.Nodup)(u v:ℂ)(h:u-v+I≠0):
    Commute (Crow s u) (Crow s v):=by
  have E:=mono_component s hs u v 1 0 1 0
  change (u-v) • bracket (Crow s u) (Crow s v)=
      I • (Crow s v*Crow s u-Crow s u*Crow s v) at E
  rw [show Crow s v*Crow s u-Crow s u*Crow s v = -(Crow s u*Crow s v-Crow s v*Crow s u) by exact (neg_sub _ _).symm] at E
  change (u-v) • bracket (Crow s u) (Crow s v)=I • -bracket (Crow s u) (Crow s v) at E
  have Z:(u-v+I) • bracket (Crow s u) (Crow s v)=0:=by
    rw [add_smul,E,smul_neg,neg_add_cancel]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Z).resolve_left h)

theorem actual_C_real_exchange {n:ℕ}(s:List (Fin n))(hs:s.Nodup)(u v:ℝ):
    Commute (Crow s (u:ℂ)) (Crow s (v:ℂ)):=by
  apply actual_C_exchange s hs
  intro H
  have E:=congrArg Complex.im H
  simp at E

private theorem solve_exchange {B:Type*}[AddCommGroup B][Module ℂ B](u v:ℂ)
    (h:u≠v)(a b c:B)(E:(u-v) • (a-b)=I • (b-c)):
      a=(1+I/(u-v)) • b-(I/(u-v)) • c:=by
  have V:=congrArg (fun z:B=>(u-v)⁻¹ • z) E
  simp only [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr h),one_smul] at V
  have D: (u-v)⁻¹*I=I/(u-v):=by rw [div_eq_mul_inv,mul_comm]
  rw [D,smul_sub] at V
  rw [add_smul,one_smul]
  calc
    a=(a-b)+b:=by abel
    _=_:=by rw [V]; abel

theorem actual_A_C_offshell {n:ℕ}(s:List (Fin n))(hs:s.Nodup)(u v:ℂ)(h:u≠v):
    Arow s u*Crow s v=(1+I/(u-v)) • (Crow s v*Arow s u)-
      (I/(u-v)) • (Crow s u*Arow s v):=
  solve_exchange u v h _ _ _ (mono_component s hs u v 0 0 1 0)

#print axioms mono_component
#print axioms actual_C_real_exchange
#print axioms actual_A_C_offshell
end AdS5CFT4.Perturbative.SL2.FullRTT
