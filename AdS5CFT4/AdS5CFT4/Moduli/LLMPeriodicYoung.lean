import AdS4CFT3.D4FluxHalfBPSFermiSea
import AdS5CFT4.Moduli.LLMPeriodicBlocks
import AdS5CFT4.Moduli.LLMBargmannSea
import AdS5CFT4.Moduli.LLMSuperstarField
import AdS5CFT4.Moduli.LLMConnectionBounds
/-! Exact finite-N periodic Young occupation (k−1)i and genuine
Gaussian coherent-projector diagonal. The periodic sampling
bound yields a uniform 1/k gray disk at every positive bulk
height tested against L¹ kernels, not a universal half-BPS
geometry for all states at the same charge. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Periodic
open Real Filter Set Metric MeasureTheory AdS4CFT3.D4FluxHalfBPSFermiSea
open scoped Topology BigOperators

def periodicYoung(k N:ℕ):GNO N:=⟨fun i=>(k-1)*i.val,fun i j h=>Nat.mul_le_mul_left (k-1) h⟩
def periodicLevelSet(k N:ℕ):Finset ℕ:=(Finset.range N).image (fun i=>k*i)
theorem actual_levels{k N:ℕ}(K:0<k)(i:Fin N):
    (fill (periodicYoung k N)).1 i=k*i.val:=by
  change (k-1)*i.val+i.val=k*i.val
  calc
    _=(k-1)*i.val+1*i.val:=by simp
    _=_:=by rw [←Nat.add_mul,Nat.sub_add_cancel K]
theorem actual_boxes(k N:ℕ):boxes (periodicYoung k N)=(k-1)*staircase N:=by
  unfold boxes periodicYoung staircase
  exact (Finset.mul_sum ..).symm

theorem actual_symbol{k N:ℕ}(K:0<k)(z:ℂ):
    coherentFill (periodicLevelSet k N) z=residueSea k N (‖z‖^2):=by
  rw [coherent_trace,periodicLevelSet,residueSea,Finset.sum_image]
  intro i hi j hj eq
  exact Nat.eq_of_mul_eq_mul_left K eq

def soft(k N:ℕ)(p:ℂ):ℝ:=residueSea k N (‖p‖^2*N)
theorem periodic_ae{k:ℕ}(K:0<k):∀ᵐ p:ℂ,Tendsto (fun N=>soft k N p) atTop
    (𝓝 ((ball (0:ℂ) (sqrt (k:ℝ))).indicator (fun _=>1/(k:ℝ)) p)):=by
  have ns:∀ᵐ p:ℂ,p∉sphere (0:ℂ) (sqrt (k:ℝ)):=by
    rw [ae_iff];simpa only [not_not,ofPred_mem_eq] using Measure.addHaar_sphere (volume:Measure ℂ) (0:ℂ) (sqrt (k:ℝ))
  filter_upwards [ns,volume.ae_ne (0:ℂ)] with p hp h0
  have kn:0<(k:ℝ):=by exact_mod_cast K
  have E:sqrt (k:ℝ)^2=(k:ℝ):=sq_sqrt kn.le
  have off:‖p‖^2≠(k:ℝ):=by
    intro H
    apply hp
    rw [Metric.mem_sphere,dist_zero_right]
    exact (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp (H.trans E.symm)
  have L:=residue_limit K (sq_pos_of_pos (norm_pos_iff.mpr h0)) off
  by_cases H:‖p‖<sqrt (k:ℝ)
  · rw [indicator_of_mem (show p∈ball (0:ℂ) (sqrt (k:ℝ)) by simpa [Metric.mem_ball] using H)]
    have q:‖p‖^2<(k:ℝ):=by rw [←E];exact (sq_lt_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr H
    simpa [soft,q] using L
  · rw [indicator_of_notMem (show p∉ball (0:ℂ) (sqrt (k:ℝ)) by simpa [Metric.mem_ball] using H)]
    have q:¬‖p‖^2<(k:ℝ):=by
      rw [←E]
      intro L
      exact H ((sq_lt_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp L)
    simpa [soft,q] using L

theorem periodic_probes{k:ℕ}(K:0<k)(f:ℂ→ℝ)(fi:Integrable f):
    Tendsto (fun N=>∫p:ℂ,f p*soft k N p) atTop
      (𝓝 ((1/(k:ℝ))*(∫p in ball (0:ℂ) (sqrt (k:ℝ)),f p))) :=by
  rw [←integral_const_mul,←integral_indicator measurableSet_ball]
  have Co(N:ℕ):Continuous (soft k N):=by unfold soft residueSea weight;fun_prop
  apply tendsto_integral_of_dominated_convergence (F:=fun N p=>f p*soft k N p) (fun p=>‖f p‖)
    (fun N=>(fi.aestronglyMeasurable.mul (Co N).aestronglyMeasurable)) fi.norm
  · intro N
    filter_upwards with p
    have E:=residue_bounded (N:=N) K (x:=‖p‖^2*N) (by positivity)
    rw [norm_mul,Real.norm_eq_abs (soft k N p),abs_of_nonneg (show 0≤soft k N p from E.1)]
    exact mul_le_of_le_one_right (norm_nonneg _) E.2
  · filter_upwards [periodic_ae K] with p H
    by_cases B:p∈ball (0:ℂ) (sqrt (k:ℝ))
    · simpa [indicator_of_mem B,mul_comm] using H.const_mul (f p)
    · simpa [indicator_of_notMem B] using H.const_mul (f p)

theorem superstar_bulk_scalar{k:ℕ}(Kp:0<k)(ρ:ℝ){y:ℝ}(Y:0<y)(P:0≤ρ):
    Tendsto (fun N:ℕ=>1/2-∫p:ℂ,K y ((ρ:ℂ)-p)*soft k N p) atTop
      (𝓝 (Superstar.greyZ ((k:ℝ)-1) ρ y)):=by
  -- Exact filling and radius dictionary q=k−1.
  have E:Superstar.rad ((k:ℝ)-1)=sqrt (k:ℝ):=by unfold Superstar.rad;ring_nf
  have A:Superstar.fill ((k:ℝ)-1)=1/(k:ℝ):=by unfold Superstar.fill;congr 1;ring
  rw [←(Superstar.actual_grey_fields ((k:ℝ)-1) P Y).1]
  unfold Superstar.scalarIntegral
  rw [E,A,integral_const_mul]
  exact (periodic_probes Kp _ ((K_int Y).comp_sub_left (ρ:ℂ))).const_sub _

theorem superstar_bulk_connection{k:ℕ}(Kp:0<k)(ρ:ℝ){y:ℝ}(Y:0<y)(P:0≤ρ):
    Tendsto (fun N:ℕ=>∫p:ℂ,(ρ*VY (ρ-p.re) (-p.im) y)*soft k N p) atTop
      (𝓝 (Superstar.greyV ((k:ℝ)-1) ρ y)):=by
  have E:Superstar.rad ((k:ℝ)-1)=sqrt (k:ℝ):=by unfold Superstar.rad;ring_nf
  have A:Superstar.fill ((k:ℝ)-1)=1/(k:ℝ):=by unfold Superstar.fill;congr 1;ring
  rw [←(Superstar.actual_grey_fields ((k:ℝ)-1) P Y).2]
  unfold Superstar.connectionIntegral
  rw [E,A,integral_const_mul]
  apply periodic_probes Kp
  simpa only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub] using
    (((connection_kernels Y).2.comp_sub_left (ρ:ℂ)).const_mul ρ)

theorem actual_box_formula(k N:ℕ):
    2*boxes (periodicYoung k N)=(k-1)*N*(N-1):=by
  rw [actual_boxes,show 2*((k-1)*staircase N)=(k-1)*(2*staircase N) by ring]
  have T:2*staircase N=N*(N-1):=by rw [staircase,Fin.sum_univ_eq_sum_range (fun i:ℕ=>i) N,mul_comm,Finset.sum_range_id_mul_two]
  rw [T]
  ring

theorem box_density{k:ℕ}(K:0<k):
    Tendsto (fun N:ℕ=>(boxes (periodicYoung k N):ℝ)/(N:ℝ)^2) atTop (𝓝 (((k:ℝ)-1)/2)):=by
  have T:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have L:=((T.const_sub 1).const_mul (((k:ℝ)-1)/2))
  simp at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N Np
  have E:=congrArg (fun n:ℕ=>(n:ℝ)) (actual_box_formula k N)
  push_cast [Nat.cast_sub K,Nat.cast_sub (show 1≤N by omega)] at E
  field_simp [show (N:ℝ)≠0 by exact_mod_cast Np.ne']
  nlinarith only [E]

#print axioms actual_levels
#print axioms actual_boxes
#print axioms actual_symbol
#print axioms periodic_probes
#print axioms superstar_bulk_scalar
#print axioms superstar_bulk_connection
#print axioms box_density
end AdS5CFT4.Moduli.LLM.Periodic
