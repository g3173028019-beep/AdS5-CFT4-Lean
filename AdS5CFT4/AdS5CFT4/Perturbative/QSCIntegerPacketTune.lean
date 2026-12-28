import AdS5CFT4.Perturbative.QSCIntegerPacket

/-! Tune one actual Laurent coefficient without
changing any already constructed earlier order of
the four-column packet. This is essential for the
two successive odd-dimension resonant steps. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

def integerLaurentShift(g d:ℝ)(A:Vec4)(k:ℕ)(j:Fin 4)(f:Fin 4→ℂ→ℂ)(t:ℂ)(a:Fin 4)(x:ℂ):ℂ:=
  f a x+resonantLaurentDirection g k (t • (kinLeading A d).col j) a x

theorem integer_laurent_shift_packet(g d:ℝ)(G:0<g)(D:4<d)(A:Vec4)(k:ℕ)(K:0<k)(i j:Fin 4)
    (f:Fin 4→ℂ→ℂ)(P:EvenAnalytic (reducedLaurentP g f))(P0:reducedLaurentP g f 0=A)
    (L:∀a,A a*chiAction A a=kinProducts d a)(S:IntegerPacket (reducedLaurentP g f) A d k):
    ∃t:ℂ,∃T:IntegerPacket (reducedLaurentP g (integerLaurentShift g d A k j f t)) A d k,
      leadingObstruction A d j (T i)=0:=by
  let p:=reducedLaurentP g f
  let r:=fun w=>chiAction (p w)
  let C:=kinLeading A d
  let t:=I*leadingObstruction A d j (S i)/resonantSlope i j
  let dp:=resonantReducedDirection g k (t • C.col j)
  let dr:=fun w=>chiAction (dp w)
  have R:=chiAction_even_analytic p P
  have R0:r 0=chiAction A:=by change chiAction (reducedLaurentP g f 0)=_;rw [P0]
  have DP:EvenAnalytic dp:=resonant_direction_even g G k _
  have DR:EvenAnalytic dr:=chiAction_even_analytic _ DP
  have DP0:dp 0=t • C.col j:=resonant_direction_zero g G k _
  have DR0:dr 0=chiAction (t • C.col j):=by change chiAction (dp 0)=_;rw [DP0]
  let T:∀b:Fin 4,ColumnSeed (sourceShift p dp k) (sourceShift r dr k) kinM (kinH d b) (C.col b) k:=
    fun b=>(S b).sourcePerturb dp dr P R DP DR
  have H:leadingObstruction A d j (T i)=0:=by
    have E:=generic_resonance_variation (S i) K D L P R P0 R0 t dp dr DP DR DP0 DR0
    change leadingObstruction A d j (T i)=_ at E
    rw [E]
    unfold t
    field_simp [resonantSlope_ne i j]
    simp [I_sq]
  refine ⟨t,?_⟩
  unfold integerLaurentShift
  rw [resonant_actual_source_shift]
  change ∃T0:IntegerPacket (sourceShift p dp k) A d k,leadingObstruction A d j (T0 i)=0
  unfold IntegerPacket
  rw [chiAction_sourceShift]
  exact ⟨T,H⟩

theorem integer_laurent_shift_preserves(g d:ℝ)(A:Vec4)(k:ℕ)(K:0<k)(j:Fin 4)(f:Fin 4→ℂ→ℂ)(t:ℂ)(R:ℝ)
    (F:∀a z,‖z‖<R→AnalyticAt ℂ (f a) z)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=A a):
    (∀a z,‖z‖<R→AnalyticAt ℂ (integerLaurentShift g d A k j f t a) z) ∧
    ∀a,(g:ℂ)^(kinMInt a)*integerLaurentShift g d A k j f t a 0=A a:=by
  refine ⟨fun a z Z=>resonant_laurent_analytic g k _ f R F a z Z,?_⟩
  intro a
  unfold integerLaurentShift
  rw [resonant_laurent_leading_unchanged g k K,L]

theorem integer_laurent_leading(g:ℝ)(A:Vec4)(f:Fin 4→ℂ→ℂ)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=A a):
    reducedLaurentP g f 0=A:=by
  funext a
  exact (reducedLaurentP_leading _ _ _).trans (L a)

#print axioms integer_laurent_shift_packet
end AdS5CFT4.Perturbative.QSC.MixedQ
