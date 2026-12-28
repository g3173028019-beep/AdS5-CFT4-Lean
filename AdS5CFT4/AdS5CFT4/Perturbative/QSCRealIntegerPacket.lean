import AdS5CFT4.Perturbative.QSCResonantRealTuning

/-! Actual real-row four-column seed packet at any
dimension, including singular resonances. The
complex existence proof is strengthened by the
genuine signed-conjugate correction at each step. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
open scoped ComplexConjugate

abbrev RealIntegerPacket(p:ℂ→Vec4)(d:ℝ)(k:ℕ):Type:=
  {S:IntegerPacket p (kinInputA d) d k // ∀i,Reality (-kinRealitySign) (S i).B}

theorem real_integer_packet_advance {p:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:RealIntegerPacket p d k)
    (K:0<k)(D:4<d)(P:EvenAnalytic p)(P0:p 0=kinInputA d)(PG:RealGerm kinRealitySign p)
    (H:∀i j,kinH d i-2*(k:ℂ)=kinH d j→leadingObstruction (kinInputA d) d j (S.val i)=0):
    Nonempty (RealIntegerPacket p d (k+1)):=by
  classical
  let r:=fun w=>chiAction (p w)
  let C:=kinLeading (kinInputA d) d
  have R:=chiAction_even_analytic p P
  have RG:=chi_reality_germ kinRealitySign kinRealitySigns p PG
  have R0:r 0=chiAction (kinInputA d):=by change chiAction (p 0)=_;rw [P0]
  have E:exponentMatrix kinM (p 0) (r 0)*C=C*diagonal (kinH d):=by
    rw [P0,R0]
    exact kin_leading_matrix_all _ _ d D (kinInputA_products d)
  have N:=kin_leading_det_all _ _ d D (kinInputA_products d)
  have Q(i:Fin 4):∃c:Vec4,coeffOperator kinM (p 0) (r 0) (kinH d i-2*(k:ℂ))*ᵥc= -I • (S.val i).rem 0:=by
    by_cases Z:∀j,kinH d i-2*(k:ℂ)≠kinH d j
    · exact coeffOperator_solve _ _ _ _ _ N E _ Z _
    · push_neg at Z
      obtain ⟨j,J⟩:=Z
      rw [J]
      exact (coeffOperator_resonant_solvable _ _ _ _ _ N E (kinH_injective d D) j _).mpr (H i j J)
  have V(i:Fin 4):∃T:ColumnSeed p r kinM (kinH d i) (C.col i) (k+1),Reality (-kinRealitySign) T.B:=
    realSeed_next_solvable (S.val i) K kinRealitySigns.1 P R PG RG (S.property i) kin_real_m (kin_real_h d i) (Q i)
  choose T HT using V
  exact ⟨⟨T,HT⟩⟩

theorem real_integer_packet_initial(p:ℂ→Vec4)(d:ℝ)(D:4<d)(P:EvenAnalytic p)(P0:p 0=kinInputA d)
    (PG:RealGerm kinRealitySign p)(n:ℕ)
    (NR:∀k:ℕ,0<k→k<n+1→∀i j,kinH d i-2*(k:ℂ)≠kinH d j):
    Nonempty (RealIntegerPacket p d (n+1)):=by
  classical
  induction n with
  | zero =>
    let r:=fun w=>chiAction (p w)
    have R:=chiAction_even_analytic p P
    have R0:r 0=chiAction (kinInputA d):=by change chiAction (p 0)=_;rw [P0]
    have V(i:Fin 4):coeffOperator kinM (p 0) (r 0) (kinH d i)*ᵥ(kinLeading (kinInputA d) d).col i=0:=by
      rw [P0,R0]
      exact kin_col_homogeneous_all _ _ d D (kinInputA_products d) i
    have E(i:Fin 4):∃T:ColumnSeed p r kinM (kinH d i) ((kinLeading (kinInputA d) d).col i) 1,
        Reality (-kinRealitySign) T.B:=by
      obtain ⟨T,T0⟩:=seed_first_exact p r kinM (kinH d i) _ P R (V i)
      refine ⟨T,?_⟩
      rw [T0]
      exact kin_lead_reality _ _ d (kinInputA_conj d) i
    choose T HT using E
    exact ⟨⟨T,HT⟩⟩
  | succ n ih =>
    obtain ⟨S⟩:=ih (fun k K K0=>NR k K (by omega))
    exact real_integer_packet_advance S (by omega) D P P0 PG
      (fun i j J=>False.elim ((NR (n+1) (by omega) (by omega) i j) J))

theorem real_integer_packet_extend {p:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:RealIntegerPacket p d k)
    (K:0<k)(D:4<d)(P:EvenAnalytic p)(P0:p 0=kinInputA d)(PG:RealGerm kinRealitySign p)(n:ℕ)
    (NR:∀m:ℕ,k≤m→m<k+n→∀i j,kinH d i-2*(m:ℂ)≠kinH d j):
    Nonempty (RealIntegerPacket p d (k+n)):=by
  induction n with
  | zero =>exact ⟨S⟩
  | succ n ih =>
    obtain ⟨T⟩:=ih (fun m M M0=>NR m M (by omega))
    exact real_integer_packet_advance (k:=k+n) T (by omega) D P P0 PG
      (fun i j J=>False.elim ((NR (k+n) (by omega) (by omega) i j) J))

#print axioms real_integer_packet_advance
#print axioms real_integer_packet_extend
end AdS5CFT4.Perturbative.QSC.MixedQ
