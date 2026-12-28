import AdS5CFT4.Perturbative.QSCRealIntegerPacketGlobal
import AdS5CFT4.Perturbative.QSCIntegerPairShift
import AdS5CFT4.Perturbative.QSCIntegerParity

/-! Every integer resonance above Δ=4 can be passed
within the original physical real/imaginary Laurent
slice. The actual adjustments are purely imaginary
in the selected leading-eigenvector parametrization,
so preserve physical P reality. The true ordered
upper mixed-Q solution obeys the actual reflection
law in the same gauge. Nonlinear gluing selection
remains an independent unsolved condition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
open scoped ComplexConjugate

theorem real_even_integer_tuned_global(g:ℝ)(G:0<g)(k:ℕ)(K:2<k)
    (f:Fin 4→ℂ→ℂ)(R:ℝ)(R1:1<R)(F:∀a z,‖z‖<R→AnalyticAt ℂ (f a) z)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA (2*(k:ℝ)) a)
    (FR:LaurentReality kinRealitySign f):
    ∃t:ℂ,let d:=2*(k:ℝ)
      let f1:=integerLaurentShift g d (kinInputA d) k 2 f t
      conj t= -t ∧ LaurentReality kinRealitySign f1 ∧
      (∀a z,‖z‖<R→AnalyticAt ℂ (f1 a) z) ∧
      (∀a,(g:ℂ)^(kinMInt a)*f1 a 0=kinInputA d a) ∧
      ∃T:AnalyticPhysicalTrial g d f1,∀z,0<z.im→T.mixed.Q (upperFlip z)=matrixReflection kinRealitySign d (T.mixed.Q z):=by
  let d:=2*(k:ℝ)
  let A:=kinInputA d
  let p:=reducedLaurentP g f
  have D:4<d:=even_dim_gt_four k K
  have F0:LaurentAnalytic f:=fun a z Z=>F a z (Z.trans R1)
  have P:=reducedLaurentP_even_analytic g G f F0
  have P0:p 0=A:=integer_laurent_leading g A f L
  have PG:=reduced_laurent_reality_germ kinRealitySign f FR g
  have N:k-1+1=k:=by omega
  have E:Nonempty (RealIntegerPacket p d k):=by
    rw [←N]
    exact real_integer_packet_initial p d D P P0 PG (k-1)
      (fun n N0 N1 i j H=>by
        have Z:=(even_dim_resonance k K n N0 i j).mp H
        omega)
  obtain ⟨S⟩:=E
  let t:=realTuneParam S 0 2
  let T:=realTunedPacket g d G k 0 2 f P S
  have T0:=realTuned_obstruction g d G D k (by omega) 0 2 f P P0 S
  have TG:=realTuneParam_imaginary g d D k 0 2 f FR S
  have FR1:=realTuneSource_Reality g d D k 0 2 f FR S
  let f1:=integerLaurentShift g d A k 2 f t
  let p1:=reducedLaurentP g f1
  have ⟨F1,L1⟩:=integer_laurent_shift_preserves g d A k (by omega) 2 f t R F L
  have F2:LaurentAnalytic f1:=fun a z Z=>F1 a z (Z.trans R1)
  have P1:=reducedLaurentP_even_analytic g G f1 F2
  have P10:p1 0=A:=integer_laurent_leading g A f1 L1
  have PG1:=reduced_laurent_reality_germ kinRealitySign f1 FR1 g
  have B:=actual_even_pair_compatibility k K (T.val 0) (T.val 1)
  have T1:leadingObstruction A d 3 (T.val 1)=0:=
    kin_paired_residual_implication A d D (kinInputA_products d) _ _ B T0
  obtain ⟨U⟩:=real_integer_packet_advance T (by omega) D P1 P10 PG1
    (fun i j J=>by
      have H:=(even_dim_resonance k K k (by omega) i j).mp J
      rcases H.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact T0
      · exact T1)
  have Z:=real_integer_packet_global g d G D (k+1) (by omega) f1 F2 L1 FR1 U
    (fun n N0 i j H=>by
      have H0:=(even_dim_resonance k K n (by omega) i j).mp H
      omega)
  exact ⟨t,TG,FR1,F1,L1,Z⟩

theorem real_odd_integer_tuned_global(g:ℝ)(G:0<g)(k:ℕ)(K:2≤k)
    (f:Fin 4→ℂ→ℂ)(R:ℝ)(R1:1<R)(F:∀a z,‖z‖<R→AnalyticAt ℂ (f a) z)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA (2*(k:ℝ)+1) a)
    (FR:LaurentReality kinRealitySign f):
    ∃t u:ℂ,let d:=2*(k:ℝ)+1
      let f1:=integerLaurentShift g d (kinInputA d) k 3 f t
      let f2:=integerLaurentShift g d (kinInputA d) (k+1) 2 f1 u
      conj t= -t ∧ conj u= -u ∧ LaurentReality kinRealitySign f2 ∧
      (∀a z,‖z‖<R→AnalyticAt ℂ (f2 a) z) ∧
      (∀a,(g:ℂ)^(kinMInt a)*f2 a 0=kinInputA d a) ∧
      ∃T:AnalyticPhysicalTrial g d f2,∀z,0<z.im→T.mixed.Q (upperFlip z)=matrixReflection kinRealitySign d (T.mixed.Q z):=by
  let d:=2*(k:ℝ)+1
  let A:=kinInputA d
  let p:=reducedLaurentP g f
  have D:4<d:=odd_dim_gt_four k K
  have F0:LaurentAnalytic f:=fun a z Z=>F a z (Z.trans R1)
  have P:=reducedLaurentP_even_analytic g G f F0
  have P0:p 0=A:=integer_laurent_leading g A f L
  have PG:=reduced_laurent_reality_germ kinRealitySign f FR g
  have N:k-1+1=k:=by omega
  have E:Nonempty (RealIntegerPacket p d k):=by
    rw [←N]
    exact real_integer_packet_initial p d D P P0 PG (k-1)
      (fun n N0 N1 i j H=>by
        have Z:=(odd_dim_resonance k K n N0 i j).mp H
        rcases Z with ⟨J,_,_⟩|⟨J,_,_⟩ <;>omega)
  obtain ⟨S⟩:=E
  let t:=realTuneParam S 0 3
  let T:=realTunedPacket g d G k 0 3 f P S
  have T0:=realTuned_obstruction g d G D k (by omega) 0 3 f P P0 S
  have TG:=realTuneParam_imaginary g d D k 0 3 f FR S
  have FR1:=realTuneSource_Reality g d D k 0 3 f FR S
  let f1:=integerLaurentShift g d A k 3 f t
  let p1:=reducedLaurentP g f1
  have ⟨F1,L1⟩:=integer_laurent_shift_preserves g d A k (by omega) 3 f t R F L
  have F10:LaurentAnalytic f1:=fun a z Z=>F1 a z (Z.trans R1)
  have P1:=reducedLaurentP_even_analytic g G f1 F10
  have P10:p1 0=A:=integer_laurent_leading g A f1 L1
  have PG1:=reduced_laurent_reality_germ kinRealitySign f1 FR1 g
  obtain ⟨U⟩:=real_integer_packet_advance T (by omega) D P1 P10 PG1
    (fun i j J=>by
      have H:=(odd_dim_resonance k K k (by omega) i j).mp J
      rcases H with ⟨_,rfl,rfl⟩|⟨N,_,_⟩
      · exact T0
      · omega)
  let u:=realTuneParam U 1 2
  let V:=realTunedPacket g d G (k+1) 1 2 f1 P1 U
  have V0:=realTuned_obstruction g d G D (k+1) (by omega) 1 2 f1 P1 P10 U
  have UG:=realTuneParam_imaginary g d D (k+1) 1 2 f1 FR1 U
  have FR2:=realTuneSource_Reality g d D (k+1) 1 2 f1 FR1 U
  let f2:=integerLaurentShift g d A (k+1) 2 f1 u
  let p2:=reducedLaurentP g f2
  have ⟨F2,L2⟩:=integer_laurent_shift_preserves g d A (k+1) (by omega) 2 f1 u R F1 L1
  have F20:LaurentAnalytic f2:=fun a z Z=>F2 a z (Z.trans R1)
  have P2:=reducedLaurentP_even_analytic g G f2 F20
  have P20:p2 0=A:=integer_laurent_leading g A f2 L2
  have PG2:=reduced_laurent_reality_germ kinRealitySign f2 FR2 g
  obtain ⟨W⟩:=real_integer_packet_advance V (by omega) D P2 P20 PG2
    (fun i j J=>by
      have H:=(odd_dim_resonance k K (k+1) (by omega) i j).mp J
      rcases H with ⟨N,_,_⟩|⟨_,rfl,rfl⟩
      · omega
      · exact V0)
  have Z:=real_integer_packet_global g d G D (k+2) (by omega) f2 F20 L2 FR2 W
    (fun n N0 i j H=>by
      have H0:=(odd_dim_resonance k K n (by omega) i j).mp H
      rcases H0 with ⟨J,_,_⟩|⟨J,_,_⟩ <;>omega)
  exact ⟨t,u,TG,UG,FR2,F2,L2,Z⟩

#print axioms real_even_integer_tuned_global
#print axioms real_odd_integer_tuned_global
end AdS5CFT4.Perturbative.QSC.MixedQ
