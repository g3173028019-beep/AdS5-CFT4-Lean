import AdS5CFT4.Localization.CurvatureNotebookAngleParity
/-! Actual product-circle translation invariance for
continuous separately periodic functions and for the
angular coefficient jets constructed above. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (circle2)
open AdS5CFT4.Localization.SchurGas (circle)
open AdS5CFT4.Localization.CurvatureNotebookBessel (circle_shift_integral)

structure TorusPeriodic(f:Point→ℂ):Prop where
  x:∀t s,f (t+1,s)=f (t,s)
  y:∀t s,f (t,s+1)=f (t,s)

lemma torus_const(q:ℂ):TorusPeriodic (fun _=>q):=⟨fun _ _=>rfl,fun _ _=>rfl⟩
lemma torus_add{f h:Point→ℂ}(F:TorusPeriodic f)(H:TorusPeriodic h):TorusPeriodic (fun p=>f p+h p):=
  ⟨fun t s=>by rw [F.x,H.x],fun t s=>by rw [F.y,H.y]⟩
lemma torus_mul{f h:Point→ℂ}(F:TorusPeriodic f)(H:TorusPeriodic h):TorusPeriodic (fun p=>f p*h p):=
  ⟨fun t s=>by rw [F.x,H.x],fun t s=>by rw [F.y,H.y]⟩
lemma torus_scale{f:Point→ℂ}(F:TorusPeriodic f)(q:ℂ):TorusPeriodic (fun p=>q*f p):=
  torus_mul (torus_const q) F
lemma torus_x{f:ℝ→ℂ}(F:Function.Periodic f 1):TorusPeriodic (fun p=>f p.1):=
  ⟨fun t _=>F t,fun _ _=>rfl⟩
lemma torus_y{f:ℝ→ℂ}(F:Function.Periodic f 1):TorusPeriodic (fun p=>f p.2):=
  ⟨fun _ _=>rfl,fun _ s=>F s⟩

structure JetPeriodic(J:FuncJet):Prop where
  a:TorusPeriodic J.a
  b:TorusPeriodic J.b
  c:TorusPeriodic J.c

lemma fj_const_per(a:Point→ℂ)(A:TorusPeriodic a):JetPeriodic (fjConst a):=
  ⟨A,torus_const 0,torus_const 0⟩
lemma fj_add_per{J K:FuncJet}(A:JetPeriodic J)(B:JetPeriodic K):JetPeriodic (J+K):=
  ⟨torus_add A.a B.a,torus_add A.b B.b,torus_add A.c B.c⟩
lemma fj_mul_per{J K:FuncJet}(A:JetPeriodic J)(B:JetPeriodic K):JetPeriodic (J*K):=
  ⟨torus_mul A.a B.a,torus_add (torus_mul A.a B.b) (torus_mul A.b B.a),
    torus_add (torus_add (torus_mul A.a B.c) (torus_mul A.b B.b)) (torus_mul A.c B.a)⟩
lemma fj_scale_per{J:FuncJet}(A:JetPeriodic J)(q:ℂ):JetPeriodic (fjScale q J):=
  ⟨torus_scale A.a q,torus_scale A.b q,torus_scale A.c q⟩
lemma expFJ_per(v:Point→ℂ)(V:TorusPeriodic v):JetPeriodic (expFJ v):=by
  constructor
  · exact torus_const 1
  · exact V
  · constructor <;> intro t s
    · unfold expFJ
      dsimp only
      rw [V.x]
    · unfold expFJ
      dsimp only
      rw [V.y]

theorem actual_torus_shift(f:Point→ℂ)(F:Continuous f)(P:TorusPeriodic f):
    (∫p,f (halfShift p) ∂circle2)=∫p,f p ∂circle2:=by
  have C:Continuous halfShift:=
    (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
  have A:Integrable (fun p=>f (halfShift p)) circle2:=circle_integrable (F.comp C)
  have B:Integrable f circle2:=circle_integrable F
  unfold circle2 at *
  rw [integral_prod _ A,integral_prod _ B]
  have E(t:ℝ):(∫s,f (halfShift (t,s)) ∂circle)=∫s,f (t+1/2,s) ∂circle:=
    circle_shift_integral (fun s=>f (t+1/2,s)) (fun s=>P.y (t+1/2) s) (1/2)
  simp_rw [E]
  have H:Function.Periodic (fun t=>∫s,f (t,s) ∂circle) 1:=by
    intro t
    dsimp only
    simp_rw [P.x]
  exact circle_shift_integral _ H (1/2)

theorem odd_torus_zero(f:Point→ℂ)(F:Continuous f)(P:TorusPeriodic f)
    (H:∀p,f (halfShift p)= -f p):(∫p,f p ∂circle2)=0:=by
  have E:=actual_torus_shift f F P
  simp_rw [H,integral_neg] at E
  linear_combination (-1/2:ℂ)*E

#print axioms actual_torus_shift
#print axioms odd_torus_zero
end AdS5CFT4.Localization.CurvatureWeakJet

namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
lemma qS_torus(s:ℝ):TorusPeriodic (fun p=>qS p s):=torus_x (projectionWeight_periodic_t s)
lemma qA_torus(s:ℝ):TorusPeriodic (fun p=>qA p s):=torus_const _
lemma qB_torus(s:ℝ):TorusPeriodic (fun p=>qB p s):=torus_const _
lemma q0_torus(g:ℝ)(Q:Point→ℝ→ℂ)(P:∀s,TorusPeriodic (fun p=>Q p s)):
    TorusPeriodic (q0 g Q):=by
  constructor <;> intro t s <;> unfold q0 expM0 qWeight
  · simp_rw [(P _).x]
  · simp_rw [(P _).y]
lemma q1_torus(g:ℝ)(Q:Point→ℝ→ℂ)(P:∀s,TorusPeriodic (fun p=>Q p s)):
    TorusPeriodic (q1 g Q):=by
  constructor <;> intro t s <;> unfold q1 expM1 qWeight
  · simp_rw [(P _).x]
  · simp_rw [(P _).y]
lemma q2_torus(g:ℝ)(Q:Point→ℝ→ℂ)(P:∀s,TorusPeriodic (fun p=>Q p s)):
    TorusPeriodic (q2 g Q):=by
  constructor <;> intro t s <;> unfold q2 expM2 qWeight
  · simp_rw [(P _).x]
  · simp_rw [(P _).y]
lemma nq_torus(g:ℝ)(Q:Point→ℝ→ℂ)(P:∀s,TorusPeriodic (fun p=>Q p s)):
    JetPeriodic (nqJet g Q):=by
  constructor
  · exact q0_torus g Q P
  · constructor <;> intro t s <;> unfold nqJet nq1 <;> dsimp only
    · rw [(q1_torus g Q P).x,(q0_torus g Q P).x,(q1_torus g qA qA_torus).x]
    · rw [(q1_torus g Q P).y,(q0_torus g Q P).y,(q1_torus g qA qA_torus).y]
  · constructor <;> intro t s <;> unfold nqJet nq2 <;> dsimp only
    · rw [(q2_torus g Q P).x,(q1_torus g Q P).x,(q0_torus g Q P).x,
       (q1_torus g qA qA_torus).x,(q2_torus g qA qA_torus).x]
    · rw [(q2_torus g Q P).y,(q1_torus g Q P).y,(q0_torus g Q P).y,
       (q1_torus g qA qA_torus).y,(q2_torus g qA qA_torus).y]
#print axioms nq_torus
end AdS5CFT4.Localization.CurvatureNotebookBessel
