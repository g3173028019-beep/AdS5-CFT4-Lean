import AdS5CFT4.Perturbative.QSCIntegerPacketGlobal
import AdS5CFT4.Perturbative.QSCIntegerPairShift
import AdS5CFT4.Perturbative.QSCIntegerParity

/-! At every even integer dimension Δ=2k>4 the
simultaneous physical exponent resonances are
coupled by the actual symplectic residual.
One true k-th Laurent coefficient tuning suffices
to construct every required finite seed and the
genuine global upper mixed-Q solution. No assertion
of physical nonlinear gluing zero or unique gauge. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

theorem even_integer_tuned_global(g:ℝ)(G:0<g)(k:ℕ)(K:2<k)
    (f:Fin 4→ℂ→ℂ)(R:ℝ)(R1:1<R)(F:∀a z,‖z‖<R→AnalyticAt ℂ (f a) z)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA (2*(k:ℝ)) a):
    ∃t:ℂ,let d:=2*(k:ℝ)
      let f1:=integerLaurentShift g d (kinInputA d) k 2 f t
      Nonempty (AnalyticPhysicalTrial g d f1) ∧
      (∀a z,‖z‖<R→AnalyticAt ℂ (f1 a) z) ∧
      ∀a,(g:ℂ)^(kinMInt a)*f1 a 0=kinInputA d a:=by
  let d:=2*(k:ℝ)
  let A:=kinInputA d
  let p:=reducedLaurentP g f
  have D:4<d:=even_dim_gt_four k K
  have F0:LaurentAnalytic f:=fun a z Z=>F a z (Z.trans R1)
  have P:=reducedLaurentP_even_analytic g G f F0
  have P0:p 0=A:=integer_laurent_leading g A f L
  have N:k-1+1=k:=by omega
  have E:Nonempty (IntegerPacket p A d k):=by
    rw [←N]
    exact integer_packet_initial p A d D P P0 (kinInputA_products d) (k-1)
      (fun n N0 N1 i j H=>by
        have Z:=(even_dim_resonance k K n N0 i j).mp H
        omega)
  obtain ⟨S⟩:=E
  obtain ⟨t,T,T0⟩:=integer_laurent_shift_packet g d G D A k (by omega) 0 2 f P P0 (kinInputA_products d) S
  let f1:=integerLaurentShift g d A k 2 f t
  let p1:=reducedLaurentP g f1
  have ⟨F1,L1⟩:=integer_laurent_shift_preserves g d A k (by omega) 2 f t R F L
  have F2:LaurentAnalytic f1:=fun a z Z=>F1 a z (Z.trans R1)
  have P1:=reducedLaurentP_even_analytic g G f1 F2
  have P10:p1 0=A:=integer_laurent_leading g A f1 L1
  have B:=actual_even_pair_compatibility k K (T 0) (T 1)
  have T1:leadingObstruction A d 3 (T 1)=0:=
    kin_paired_residual_implication A d D (kinInputA_products d) _ _ B T0
  obtain ⟨U⟩:=integer_packet_advance T (by omega) D P1 P10 (kinInputA_products d)
    (fun i j J=>by
      have H:=(even_dim_resonance k K k (by omega) i j).mp J
      rcases H.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact T0
      · exact T1)
  have Z:=integer_packet_global g d G D (k+1) (by omega) f1 F2 L1 U
    (fun n N0 i j H=>by
      have H0:=(even_dim_resonance k K n (by omega) i j).mp H
      omega)
  exact ⟨t,Z,F1,L1⟩

#print axioms even_integer_tuned_global
end AdS5CFT4.Perturbative.QSC.MixedQ
