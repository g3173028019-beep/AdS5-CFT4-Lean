import AdS5CFT4.Gauge.STULongGlobalIngoing
import AdS5CFT4.Gauge.STULongUVGlobalPhysical
/-! Six genuine independent analytic ingoing solutions,
continued throughout the original exterior, with finite
physical UV source and logarithm-subtracted response data.
A finite set is put onto one common genuine horizon band. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
abbrev HorizonData:=Fin 6→ℂ
def horizonUnit(j:Fin 6):HorizonData:=Pi.single j 1
structure IngoingBasis(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ) where
  y : Fin 6→ℝ→State15
  u : Fin 6→ℝ→State15
  analytic : ∀j,AnalyticAt ℝ (y j) 0
  seed : ∀j,y j 0=physicalSeed Q h s k (horizonUnit j)
  evolution : ∀ j r, h < r →HasDerivAt (u j) (physSlope Q h qp s k (r,u j r)) r
  δ : ℝ
  δpos : 0<δ
  matched : ∀j,EqOn (u j) (frobState Q h s (y j)) (Ioo h (h+δ))
  src : Fin 6→UVSources
  resp : Fin 6→UVResponses
  sourceLimit : ∀j,Tendsto (fun t=>uvSourceRead (uvPhysicalState (u j) t)) (𝓝[>] (0:ℝ)) (𝓝 (src j))
  responseLimit : ∀j,Tendsto (uvFiniteResponse (uvPhysicalState (u j)) (src j)) (𝓝[>] (0:ℝ)) (𝓝 (resp j))
theorem actual_ingoing_basis_exists{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    Nonempty (IngoingBasis Q h qp s (k:ℂ)):=by
  classical
  have H(j:Fin 6):=actual_global_horizon_mode hp qp temp hs hk (horizonUnit j)
  choose y u Y S E δ D M using H
  let ε:=Finset.univ.inf' Finset.univ_nonempty δ
  have εp:0<ε:=by unfold ε;rw [Finset.lt_inf'_iff];exact fun j _=>D j
  have MM(j:Fin 6):EqOn (u j) (frobState Q h s (y j)) (Ioo h (h+ε)):=by
    intro r R
    have le:ε≤δ j:=Finset.inf'_le _ (Finset.mem_univ j)
    exact M j ⟨R.1,by linarith [R.2]⟩
  have U(j:Fin 6):=actual_global_uv_limits hp qp temp hs hk (u j) (E j)
  choose src resp SL RL C ρ Cp ρp ρ0 B using U
  exact ⟨⟨y,u,Y,S,E,ε,εp,MM,src,resp,SL,RL⟩⟩
def horizonCombo{E:Type*} [AddCommMonoid E] [SMul ℂ E](u:Fin 6→ℝ→E)(c:HorizonData)(r:ℝ):E:=
  ∑j:Fin 6,c j • u j r
theorem ingoing_combo_evolve{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)
    (c:HorizonData){r:ℝ}(hr:h<r):
    HasDerivAt (horizonCombo B.u c) (physSlope Q h qp s k (r,horizonCombo B.u c r)) r:=by
  unfold horizonCombo
  have E:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(B.evolution j r hr).const_smul (c j))
  apply E.congr_deriv
  change (∑j:Fin 6,c j • physLin Q h qp s k r (B.u j r))=
    physLin Q h qp s k r (∑j:Fin 6,c j • B.u j r)
  simp [map_sum,map_smul]
theorem actual_ingoing_combo_match{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)
    (c:HorizonData):EqOn (horizonCombo B.u c) (frobState Q h s (horizonCombo B.y c)) (Ioo h (h+B.δ)):=by
  intro r R
  unfold horizonCombo
  simp_rw [B.matched _ R]
  funext i
  simp [frobState,horizonCombo,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem ingoing_combo_analytic{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)
    (c:HorizonData):AnalyticAt ℝ (horizonCombo B.y c) 0:=by
  unfold horizonCombo
  exact Finset.analyticAt_fun_sum _ (fun j _=>(show AnalyticAt ℝ (fun _:ℝ=>c j) 0 from analyticAt_const).smul (B.analytic j))
theorem ingoing_combo_seed_read{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)
    (c:HorizonData)(i:Fin 6):horizonCombo B.y c 0 (valIndex i)=c i:=by
  unfold horizonCombo
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,B.seed]
  simp_rw [show ∀j:Fin 6,physicalSeed Q h s k (horizonUnit j) (valIndex i)=horizonUnit j i from
    fun j=>(seed_values (physicalHor Q h h) s (Complex.I*k) (horNu Q h s) (horizonUnit j) i).1]
  simp [horizonUnit,Pi.single_apply,eq_comm]
#print axioms actual_ingoing_basis_exists
#print axioms ingoing_combo_seed_read
end AdS5CFT4.Gauge.STULongDual
