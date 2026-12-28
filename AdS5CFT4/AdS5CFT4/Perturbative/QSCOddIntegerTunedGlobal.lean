import AdS5CFT4.Perturbative.QSCIntegerPacketGlobal
import AdS5CFT4.Perturbative.QSCIntegerParity

/-! At every odd integer dimension Δ=2k+1>4 the
actual column 0→3 resonates at order k, column 1→2
at order k+1. Two actual successive Laurent
coefficient tunings pass them without altering the
already constructed lower seed. The genuine adaptive
global mixed solution then exists. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

theorem odd_integer_tuned_global(g:ℝ)(G:0<g)(k:ℕ)(K:2≤k)
    (f:Fin 4→ℂ→ℂ)(R:ℝ)(R1:1<R)(F:∀a z,‖z‖<R→AnalyticAt ℂ (f a) z)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA (2*(k:ℝ)+1) a):
    ∃t u:ℂ,let d:=2*(k:ℝ)+1
      let f1:=integerLaurentShift g d (kinInputA d) k 3 f t
      let f2:=integerLaurentShift g d (kinInputA d) (k+1) 2 f1 u
      Nonempty (AnalyticPhysicalTrial g d f2) ∧
      (∀a z,‖z‖<R→AnalyticAt ℂ (f2 a) z) ∧
      ∀a,(g:ℂ)^(kinMInt a)*f2 a 0=kinInputA d a:=by
  let d:=2*(k:ℝ)+1
  let A:=kinInputA d
  let p:=reducedLaurentP g f
  have D:4<d:=odd_dim_gt_four k K
  have F0:LaurentAnalytic f:=fun a z Z=>F a z (Z.trans R1)
  have P:=reducedLaurentP_even_analytic g G f F0
  have P0:p 0=A:=integer_laurent_leading g A f L
  have N:k-1+1=k:=by omega
  have E:Nonempty (IntegerPacket p A d k):=by
    rw [←N]
    exact integer_packet_initial p A d D P P0 (kinInputA_products d) (k-1)
      (fun n N0 N1 i j H=>by
        have Z:=(odd_dim_resonance k K n N0 i j).mp H
        rcases Z with ⟨J,_,_⟩|⟨J,_,_⟩ <;>omega)
  obtain ⟨S⟩:=E
  obtain ⟨t,T,T0⟩:=integer_laurent_shift_packet g d G D A k (by omega) 0 3 f P P0 (kinInputA_products d) S
  let f1:=integerLaurentShift g d A k 3 f t
  let p1:=reducedLaurentP g f1
  have ⟨F1,L1⟩:=integer_laurent_shift_preserves g d A k (by omega) 3 f t R F L
  have F10:LaurentAnalytic f1:=fun a z Z=>F1 a z (Z.trans R1)
  have P1:=reducedLaurentP_even_analytic g G f1 F10
  have P10:p1 0=A:=integer_laurent_leading g A f1 L1
  obtain ⟨U⟩:=integer_packet_advance T (by omega) D P1 P10 (kinInputA_products d)
    (fun i j J=>by
      have H:=(odd_dim_resonance k K k (by omega) i j).mp J
      rcases H with ⟨_,rfl,rfl⟩|⟨N,_,_⟩
      · exact T0
      · omega)
  obtain ⟨u,V,V0⟩:=integer_laurent_shift_packet g d G D A (k+1) (by omega) 1 2 f1 P1 P10 (kinInputA_products d) U
  let f2:=integerLaurentShift g d A (k+1) 2 f1 u
  let p2:=reducedLaurentP g f2
  have ⟨F2,L2⟩:=integer_laurent_shift_preserves g d A (k+1) (by omega) 2 f1 u R F1 L1
  have F20:LaurentAnalytic f2:=fun a z Z=>F2 a z (Z.trans R1)
  have P2:=reducedLaurentP_even_analytic g G f2 F20
  have P20:p2 0=A:=integer_laurent_leading g A f2 L2
  obtain ⟨W⟩:=integer_packet_advance V (by omega) D P2 P20 (kinInputA_products d)
    (fun i j J=>by
      have H:=(odd_dim_resonance k K (k+1) (by omega) i j).mp J
      rcases H with ⟨N,_,_⟩|⟨_,rfl,rfl⟩
      · omega
      · exact V0)
  have Z:=integer_packet_global g d G D (k+2) (by omega) f2 F20 L2 W
    (fun n N0 i j H=>by
      have H0:=(odd_dim_resonance k K n (by omega) i j).mp H
      rcases H0 with ⟨J,_,_⟩|⟨J,_,_⟩ <;>omega)
  exact ⟨t,u,Z,F2,L2⟩

#print axioms odd_integer_tuned_global
end AdS5CFT4.Perturbative.QSC.MixedQ
