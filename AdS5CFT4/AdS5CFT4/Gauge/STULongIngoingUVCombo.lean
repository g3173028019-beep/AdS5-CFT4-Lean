import AdS5CFT4.Gauge.STULongIngoingBasis
/-! Exact linear superposition of actual global physical
ingoing modes and their genuinely existing UV limits.
Normalizable response is a finite part in the same scale,
not an independent free coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def sourceCombo{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)(c:HorizonData):UVSources:=
  ∑j:Fin 6,c j • B.src j
def responseCombo{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)(c:HorizonData):UVResponses:=
  ∑j:Fin 6,c j • B.resp j
theorem actual_uv_state_combo(u:Fin 6→ℝ→State15)(c:HorizonData)(t:ℝ):
    uvPhysicalState (horizonCombo u c) t=∑j:Fin 6,c j • uvPhysicalState (u j) t:=by
  funext i
  simp only [uvPhysicalState,uvHatFromStatic,horizonCombo,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _;ring
theorem uv_source_state_combo(u:Fin 6→ℝ→State15)(c:HorizonData)(t:ℝ):
    uvSourceRead (uvPhysicalState (horizonCombo u c) t)=∑j:Fin 6,c j • uvSourceRead (uvPhysicalState (u j) t):=by
  change uvSourceC (uvPhysicalState (horizonCombo u c) t)=_
  rw [actual_uv_state_combo,map_sum]
  simp only [map_smul]
  rfl
theorem actual_combo_source_limit{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)(c:HorizonData):
    Tendsto (fun t=>uvSourceRead (uvPhysicalState (horizonCombo B.u c) t)) (𝓝[>] (0:ℝ)) (𝓝 (sourceCombo B c)):=by
  simp_rw [uv_source_state_combo]
  exact tendsto_finsetSum univ (fun j _=>(tendsto_const_nhds (x:=c j)).smul (B.sourceLimit j))
theorem actual_combo_response_read{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)(c:HorizonData)(t:ℝ):
    uvFiniteResponse (uvPhysicalState (horizonCombo B.u c)) (sourceCombo B c) t=
      ∑j:Fin 6,c j • uvFiniteResponse (uvPhysicalState (B.u j)) (B.src j) t:=by
  unfold uvFiniteResponse
  change uvResponseC (uvPhysicalState (horizonCombo B.u c) t)-Real.log t • uvTailC (sourceCombo B c)=_
  rw [actual_uv_state_combo,map_sum]
  unfold sourceCombo
  rw [map_sum]
  simp only [map_smul,Finset.sum_sub_distrib,smul_sum,smul_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm _ _ _
theorem actual_combo_response_limit{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)(c:HorizonData):
    Tendsto (uvFiniteResponse (uvPhysicalState (horizonCombo B.u c)) (sourceCombo B c))
      (𝓝[>] (0:ℝ)) (𝓝 (responseCombo B c)):=by
  have T:=tendsto_finsetSum (univ:Finset (Fin 6)) (fun j _=>(tendsto_const_nhds (x:=c j)).smul (B.responseLimit j))
  exact T.congr' (Eventually.of_forall (fun t=>(actual_combo_response_read B c t).symm))
theorem actual_combo_independent{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)
    (c:HorizonData)(Z:∀r∈Ioi h,horizonCombo B.u c r=0):c=0:=by
  funext i
  have EQ:∀ᶠ t in 𝓝[>] (0:ℝ),horizonCombo B.y c t (valIndex i)=0:=by
    filter_upwards [Ioo_mem_nhdsGT B.δpos] with t T
    have R:h+t∈Ioo h (h+B.δ):=⟨by linarith [T.1],by linarith [T.2]⟩
    have E:=actual_ingoing_combo_match B c R
    rw [Z (h+t) R.1] at E
    have H:=congrFun E (valIndex i)
    rw [frob_matter_reads] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (AdS5CFT4.Gauge.FuchsTaylor.frob_phase_ne _ _)
  have T:Tendsto (fun t=>horizonCombo B.y c t (valIndex i)) (𝓝[>] (0:ℝ))
      (𝓝 (horizonCombo B.y c 0 (valIndex i))):=
    ((continuousAt_pi.mp (ingoing_combo_analytic B c).continuousAt) (valIndex i)).continuousWithinAt.tendsto
  have E:=tendsto_nhds_unique_of_eventuallyEq T tendsto_const_nhds EQ
  rw [ingoing_combo_seed_read B c i] at E
  exact E
theorem actual_combo_state_nonzero{Q:Charge}{h:ℝ}(hp:0<h){qp:∀i,0≤Q i}
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (B:IngoingBasis Q h qp s (k:ℂ))(c:HorizonData)(cn:c≠0){r:ℝ}(hr:h<r):
    horizonCombo B.u c r≠0:=by
  intro E
  apply cn
  apply actual_combo_independent B c
  have Z(t:ℝ)(ht:h<t):HasDerivAt (fun _:ℝ=>(0:State15)) (physSlope Q h qp s (k:ℂ) (t,0)) t:=by
    rw [←physLin_apply,map_zero]
    exact hasDerivAt_const t 0
  exact actual_full_exterior_unique hp hr qp temp hs.ne' hk (horizonCombo B.u c) (fun _=>0)
    (fun t ht=>ingoing_combo_evolve B c ht) Z E
#print axioms actual_combo_source_limit
#print axioms actual_combo_response_limit
#print axioms actual_combo_state_nonzero
end AdS5CFT4.Gauge.STULongDual
