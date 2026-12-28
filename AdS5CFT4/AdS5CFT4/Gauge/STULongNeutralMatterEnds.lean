import AdS5CFT4.Gauge.STULongNeutralSturmWork
import AdS5CFT4.Gauge.STULongNeutralHorizonRead
import AdS5CFT4.Gauge.STULongUVDirichlet
/-! Actual UV and ingoing horizon work limits for the
decoupled neutral scalar and electric channels. Normalizable
BF logs and Maxwell curls are the genuine zero sources;
their finite parts are the already proved limits. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology ComplexConjugate
theorem neutral_source_tails{src:UVSources}(Z:physicalSource 2 (I*4) src=0):
    src 3=0∧src 4=0∧src 5=0∧src 6=0∧src 7=0:=by
  refine ⟨congrFun Z (1:Fin 6),congrFun Z (2:Fin 6),congrFun Z (3:Fin 6),congrFun Z (4:Fin 6),congrFun Z (5:Fin 6)⟩
theorem neutral_black_uv_limit:Tendsto (fun t:ℝ=>nBlack (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:ContinuousAt (fun t:ℝ=>nBlack (t:ℂ)) 0:=by unfold nBlack;fun_prop
  simpa [nBlack] using C.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
theorem neutral_black_hor_limit:Tendsto (fun t:ℝ=>nBlack (t:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:ContinuousAt (fun t:ℝ=>nBlack (t:ℂ)) 1:=by unfold nBlack;fun_prop
  simpa [nBlack] using C.continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto
theorem neutral_bf_uv_val{y:ℝ→State15}{src:UVSources}{resp:UVResponses}
    (R:Tendsto (uvFiniteResponse y src) (𝓝[>] (0:ℝ)) (𝓝 resp))
    (Z:physicalSource 2 (I*4) src=0)(i:Fin 2):
    Tendsto (fun t=>y t (nBFVal i)) (𝓝[>] (0:ℝ)) (𝓝 (resp (Fin.castLE (by decide) i))):=by
  have ⟨S0,S1,_,_,_⟩:=neutral_source_tails Z
  fin_cases i
  · simpa [nBFVal,uvFiniteResponse,uvResponseRead,uvSourceTail,S0,Pi.sub_apply,Pi.smul_apply] using tendsto_pi_nhds.mp R (0:Fin 5)
  · simpa [nBFVal,uvFiniteResponse,uvResponseRead,uvSourceTail,S1,Pi.sub_apply,Pi.smul_apply] using tendsto_pi_nhds.mp R (1:Fin 5)
theorem neutral_bf_uv_flux{y:ℝ→State15}{src:UVSources}
    (S:Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (Z:physicalSource 2 (I*4) src=0)(i:Fin 2):
    Tendsto (fun t:ℝ=>nBFQ (t:ℂ) (y t) i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have ⟨S0,S1,_,_,_⟩:=neutral_source_tails Z
  have A:Tendsto (fun t=>-2*y t (nBFVal i)-y t (nBFVel i)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    fin_cases i
    · simpa [nBFVal,nBFVel,uvSourceRead,S0] using tendsto_pi_nhds.mp S (3:Fin 8)
    · simpa [nBFVal,nBFVel,uvSourceRead,S1] using tendsto_pi_nhds.mp S (4:Fin 8)
  have C:=neutral_black_uv_limit.mul A
  rw [mul_zero] at C
  apply C.congr
  intro t
  unfold nBFQ
  ring
theorem neutral_el_uv_val{y:ℝ→State15}{src:UVSources}{resp:UVResponses}
    (R:Tendsto (uvFiniteResponse y src) (𝓝[>] (0:ℝ)) (𝓝 resp))
    (Z:physicalSource 2 (I*4) src=0)(i:N):
    Tendsto (fun t=>y t (nElVal i)) (𝓝[>] (0:ℝ)) (𝓝 (resp (i.addNat 2))):=by
  have ⟨_,_,S0,S1,S2⟩:=neutral_source_tails Z
  fin_cases i
  · simpa [nElVal,uvFiniteResponse,uvResponseRead,uvSourceTail,S0,Pi.sub_apply,Pi.smul_apply,Fin.addNat] using tendsto_pi_nhds.mp R (2:Fin 5)
  · simpa [nElVal,uvFiniteResponse,uvResponseRead,uvSourceTail,S1,Pi.sub_apply,Pi.smul_apply,Fin.addNat] using tendsto_pi_nhds.mp R (3:Fin 5)
  · simpa [nElVal,uvFiniteResponse,uvResponseRead,uvSourceTail,S2,Pi.sub_apply,Pi.smul_apply,Fin.addNat] using tendsto_pi_nhds.mp R (4:Fin 5)
theorem neutral_el_uv_flux{y:ℝ→State15}{src:UVSources}
    (S:Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (Z:physicalSource 2 (I*4) src=0)(i:N):
    Tendsto (fun t:ℝ=>nElQ (t:ℂ) (y t) i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have ⟨_,_,S0,S1,S2⟩:=neutral_source_tails Z
  have A:Tendsto (fun t=>-y t (nElVel i)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    fin_cases i
    · simpa [nElVel,uvSourceRead,S0] using tendsto_pi_nhds.mp S (5:Fin 8)
    · simpa [nElVel,uvSourceRead,S1] using tendsto_pi_nhds.mp S (6:Fin 8)
    · simpa [nElVel,uvSourceRead,S2] using tendsto_pi_nhds.mp S (7:Fin 8)
  have C:=neutral_black_uv_limit.mul A
  rw [mul_zero] at C
  apply C.congr
  intro t
  unfold nElQ
  ring
theorem neutral_bf_hor_flux{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))(i:Fin 2):
    Tendsto (fun t:ℝ=>nBFQ (t:ℂ) (uvPhysicalState u t) i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have H0:weight (nBFVal i)=0:=by fin_cases i <;>rfl
  have H1:weight (nBFVel i)=-1:=by fin_cases i <;>rfl
  have V:=neutral_weight_nonneg_limit dp Y M _ (Or.inl H0)
  have F:=neutral_weight_minus_flux dp Y M _ H1
  have E:=((neutral_black_hor_limit.mul V).const_mul (-2:ℂ)).sub F
  simp only [zero_mul,mul_zero,sub_zero] at E
  apply E.congr
  intro t
  unfold nBFQ
  ring
theorem neutral_el_hor_flux{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))(i:N):
    Tendsto (fun t:ℝ=>nElQ (t:ℂ) (uvPhysicalState u t) i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have H:weight (nElVel i)=-1:=by fin_cases i <;>rfl
  have F:=(neutral_weight_minus_flux dp Y M _ H).neg
  simp only [neg_zero] at F
  apply F.congr
  intro t
  unfold nElQ;ring
#print axioms neutral_bf_uv_flux
#print axioms neutral_el_hor_flux
end AdS5CFT4.Gauge.STULongDual
