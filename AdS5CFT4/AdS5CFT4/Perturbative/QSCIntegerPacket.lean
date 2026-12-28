import AdS5CFT4.Perturbative.QSCIntegerSourceTuning
import AdS5CFT4.Perturbative.QSCComplexLineSeeds

/-! Genuine four-column actual analytic seed packet.
Before a resonance it is built by ordinary forced
inversion; at a resonant step the actual projected
remainder is the only additional compatibility
required. No nonlinear physical gluing assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

abbrev IntegerPacket(p:ℂ→Vec4)(A:Vec4)(d:ℝ)(k:ℕ):Type:=
  ∀i:Fin 4,ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH d i) ((kinLeading A d).col i) k

theorem integer_packet_advance {p:ℂ→Vec4}{A:Vec4}{d:ℝ}{k:ℕ}(S:IntegerPacket p A d k)
    (K:0<k)(D:4<d)(P:EvenAnalytic p)(P0:p 0=A)
    (L:∀a,A a*chiAction A a=kinProducts d a)
    (H:∀i j,kinH d i-2*(k:ℂ)=kinH d j→leadingObstruction A d j (S i)=0):
    Nonempty (IntegerPacket p A d (k+1)):=by
  classical
  let r:=fun w=>chiAction (p w)
  let C:=kinLeading A d
  have R:=chiAction_even_analytic p P
  have R0:r 0=chiAction A:=by change chiAction (p 0)=_;rw [P0]
  have E:exponentMatrix kinM (p 0) (r 0)*C=C*diagonal (kinH d):=by
    rw [P0,R0]
    exact kin_leading_matrix_all _ _ d D L
  have N:=kin_leading_det_all _ _ d D L
  have Q(i:Fin 4):Nonempty (ColumnSeed p r kinM (kinH d i) (C.col i) (k+1)):=by
    by_cases Z:∀j,kinH d i-2*(k:ℂ)≠kinH d j
    · exact seed_next p r kinM (kinH d i) (C.col i) P R k K (S i)
        (coeffOperator_solve _ _ _ _ _ N E _ Z)
    · push_neg at Z
      obtain ⟨j,J⟩:=Z
      have V:((C⁻¹)*ᵥ(-I • (S i).rem 0)) j=0:=H i j J
      have W:∃c:Vec4,coeffOperator kinM (p 0) (r 0) (kinH d i-2*(k:ℂ))*ᵥc= -I • (S i).rem 0:=by
        rw [J]
        exact (coeffOperator_resonant_solvable _ _ _ _ _ N E (kinH_injective d D) j _).mpr V
      obtain ⟨c,W0⟩:=W
      obtain ⟨T,_⟩:=seed_next_exact p r kinM (kinH d i) (C.col i) P R k K (S i) c W0
      exact ⟨T⟩
  exact ⟨fun i=>Classical.choice (Q i)⟩

theorem integer_packet_initial(p:ℂ→Vec4)(A:Vec4)(d:ℝ)(D:4<d)(P:EvenAnalytic p)(P0:p 0=A)
    (L:∀a,A a*chiAction A a=kinProducts d a)(n:ℕ)
    (NR:∀k:ℕ,0<k→k<n+1→∀i j,kinH d i-2*(k:ℂ)≠kinH d j):
    Nonempty (IntegerPacket p A d (n+1)):=by
  classical
  induction n with
  | zero =>
    let r:=fun w=>chiAction (p w)
    have R:=chiAction_even_analytic p P
    have R0:r 0=chiAction A:=by change chiAction (p 0)=_;rw [P0]
    have V(i:Fin 4):coeffOperator kinM (p 0) (r 0) (kinH d i)*ᵥ(kinLeading A d).col i=0:=by
      rw [P0,R0]
      exact kin_col_homogeneous_all _ _ d D L i
    exact ⟨fun i=>Classical.choice (seed_first p r kinM (kinH d i) ((kinLeading A d).col i) P R (V i))⟩
  | succ n ih =>
    obtain ⟨S⟩:=ih (fun k K K0=>NR k K (by omega))
    exact integer_packet_advance S (by omega) D P P0 L
      (fun i j J=>False.elim ((NR (n+1) (by omega) (by omega) i j) J))

theorem integer_packet_extend {p:ℂ→Vec4}{A:Vec4}{d:ℝ}{k:ℕ}(S:IntegerPacket p A d k)
    (K:0<k)(D:4<d)(P:EvenAnalytic p)(P0:p 0=A)
    (L:∀a,A a*chiAction A a=kinProducts d a)(n:ℕ)
    (NR:∀m:ℕ,k≤m→m<k+n→∀i j,kinH d i-2*(m:ℂ)≠kinH d j):
    Nonempty (IntegerPacket p A d (k+n)):=by
  induction n with
  | zero =>exact ⟨S⟩
  | succ n ih =>
    obtain ⟨T⟩:=ih (fun m M M0=>NR m M (by omega))
    exact integer_packet_advance (k:=k+n) T (by omega) D P P0 L
      (fun i j J=>False.elim ((NR (k+n) (by omega) (by omega) i j) J))

theorem integer_packet_matrix {p:ℂ→Vec4}{A:Vec4}{d:ℝ}{k:ℕ}(S:IntegerPacket p A d k)(P0:p 0=A):
    Nonempty (KinMatrixSeed p (fun w=>chiAction (p w)) d k):=
  ⟨⟨fun i=>(S i).retarget (by rw [P0])⟩⟩

#print axioms integer_packet_advance
#print axioms integer_packet_extend
end AdS5CFT4.Perturbative.QSC.MixedQ
