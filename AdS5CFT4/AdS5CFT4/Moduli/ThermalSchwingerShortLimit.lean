import AdS5CFT4.Moduli.ThermalSchwingerBranch
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual short connected branch, s↓0 at finite probe radius R.
The turning chart eliminates the apparent inverse-root endpoint
singularity. Uniform compact bounds justify the true width/energy
limits and the physical near-coincident slope, rather than assuming
that every thermal connected branch is stable or dominant. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalSchwinger
open Real Set Filter MeasureTheory
open scoped Interval Topology
variable (P:Params)

def window:ℝ:=sqrt ((P.R-P.H)/2)
theorem winpos:0<window P:=sqrt_pos.mpr (by linarith [P.HR])
theorem valid_small{s:ℝ}(H:s∈Icc (-window P) (window P)):branchValid P s:=by
  have A:|s|≤window P:=abs_le.mpr H
  have E:s^2≤window P^2:=by rw [←sq_abs];exact (sq_le_sq₀ (abs_nonneg _) (winpos P).le).mpr A
  unfold window at E
  rw [sq_sqrt (by linarith [P.HR])] at E
  unfold branchValid z
  linarith only [E,P.HR]

theorem valid_zero:branchValid P 0:=by simpa [branchValid,z] using P.HR

/-- Uniform compact majorant obtained from the actual continuous
two-variable kernel, shared between width, energy and critical tilt. -/
theorem parameter_integral(F:ℝ×ℝ→ℝ)
    (C:∀s u,branchValid P s→ContinuousAt F (s,u)):
    ContinuousAt (fun s:ℝ=>∫u:ℝ in (0:ℝ)..1,F (s,u)) 0:=by
  let I:=Icc (-window P) (window P)
  let box:Set (ℝ×ℝ):=I×ˢ Icc 0 1
  have Co:ContinuousOn F box:=by
    intro x X
    exact (C x.1 x.2 (valid_small P X.1)).continuousWithinAt
  obtain ⟨K,KB⟩:BddAbove ((fun p:ℝ×ℝ=>‖F p‖) '' box):=
    (isCompact_Icc.prod isCompact_Icc).bddAbove_image Co.norm
  have N:I∈𝓝 (0:ℝ):=Icc_mem_nhds (by linarith [winpos P]) (winpos P)
  apply intervalIntegral.continuousAt_of_dominated_interval (F:=fun s u=>F (s,u)) (x₀:=0) (bound:=fun _=>K)
  · filter_upwards [N] with s S
    have c:Continuous (fun u:ℝ=>F (s,u)):=by
      apply continuous_iff_continuousAt.mpr
      intro u
      exact (C s u (valid_small P S)).comp (continuousAt_const.prodMk continuousAt_id)
    exact c.aestronglyMeasurable
  · filter_upwards [N] with s S
    filter_upwards with u U
    have U':u∈Icc (0:ℝ) 1:=by
      rw [uIoc_of_le (by norm_num: (0:ℝ)≤1)] at U
      exact ⟨U.1.le,U.2⟩
    exact KB (mem_image_of_mem _ (show (s,u)∈box from ⟨S,U'⟩))
  · exact intervalIntegrable_const
  · filter_upwards with u U
    have J:ContinuousAt (fun s:ℝ=>(s,u)) 0:=continuousAt_id.prodMk continuousAt_const
    exact (C 0 u (valid_zero P)).comp (f:=fun s:ℝ=>(s,u)) (x:=0) J

theorem A_cont:Continuous (A P):=by
  unfold A
  exact Real.continuous_sqrt.comp (by fun_prop)
theorem z_cont:Continuous (z P):=by unfold z;fun_prop
theorem r_cont:Continuous (fun p:ℝ×ℝ=>r P p.1 p.2):=by
  unfold r
  exact ((z_cont P).comp continuous_fst).add ((continuous_fst.pow 2).mul (continuous_snd.pow 2))
theorem J_cont:Continuous (fun p:ℝ×ℝ=>J P p.1 p.2):=by
  have Z:Continuous (fun p:ℝ×ℝ=>z P p.1):=(z_cont P).comp continuous_fst
  unfold J G
  exact Real.continuous_sqrt.comp (by fun_prop)

theorem xNorm_cont(s u:ℝ)(H:branchValid P s):
    ContinuousAt (fun p:ℝ×ℝ=>xNorm P p.1 p.2) (s,u):=by
  have D:A P (r P s u)*J P s u≠0:=mul_ne_zero (Apos P (rpos P H u)).ne' (Jpos P H u).ne'
  have Az:Continuous (fun p:ℝ×ℝ=>A P (z P p.1)):=(A_cont P).comp ((z_cont P).comp continuous_fst)
  have Ar:Continuous (fun p:ℝ×ℝ=>A P (r P p.1 p.2)):=(A_cont P).comp (r_cont P)
  exact ((Az.continuousAt.const_mul (2*P.L^2)).div (Ar.mul (J_cont P)).continuousAt D)

theorem energyDensity_cont(s u:ℝ)(H:branchValid P s):
    ContinuousAt (fun p:ℝ×ℝ=>A P (r P p.1 p.2)/J P p.1 p.2) (s,u):=by
  have Ar:Continuous (fun p:ℝ×ℝ=>A P (r P p.1 p.2)):=(A_cont P).comp (r_cont P)
  exact Ar.continuousAt.div (J_cont P).continuousAt (Jpos P H u).ne'

theorem widthBar_cont:ContinuousAt (widthBar P) 0:=by
  unfold widthBar
  exact (parameter_integral P _ (xNorm_cont P)).const_mul 2

theorem energyBar_cont:ContinuousAt (energyBar P) 0:=by
  unfold energyBar
  exact (parameter_integral P _ (energyDensity_cont P)).const_mul _

def J0:ℝ:=sqrt (4*P.R^3)
theorem J0pos:0<J0 P:=by unfold J0;positivity [radius_pos P P.HR]
theorem J_at_zero(u:ℝ):J P 0 u=J0 P:=by simp [J,G,z,J0]
theorem widthBar_zero:widthBar P 0=4*P.L^2/J0 P:=by
  have A:=Apos P P.HR
  unfold widthBar xNorm
  simp only [z,r,zero_pow (by decide:2≠0),zero_mul,sub_zero,add_zero,J_at_zero]
  rw [intervalIntegral.integral_const]
  simp
  field_simp [A.ne']
  <;>ring

theorem energyBar_zero:energyBar P 0=4*P.T*A P P.R/J0 P:=by
  unfold energyBar
  simp only [r,z,zero_pow (by decide:2≠0),zero_mul,sub_zero,add_zero,J_at_zero]
  rw [intervalIntegral.integral_const]
  simp
  ring

def tilt(E s:ℝ):ℝ:=energy P s-E*width P s
def tiltBar(E s:ℝ):ℝ:=energyBar P s-E*widthBar P s

theorem width_energy_limits:
    Tendsto (fun s:ℝ=>width P s/s) (𝓝[>] (0:ℝ)) (𝓝 (4*P.L^2/J0 P)) ∧
    Tendsto (fun s:ℝ=>energy P s/s) (𝓝[>] (0:ℝ)) (𝓝 (4*P.T*A P P.R/J0 P)):=by
  have H:∀ᶠ s:ℝ in 𝓝 (0:ℝ),s∈Icc (-window P) (window P):=Icc_mem_nhds (by linarith [winpos P]) (winpos P)
  have B:∀ᶠ s in 𝓝[>] (0:ℝ),branchValid P s:=
    (H.filter_mono nhdsWithin_le_nhds).mono (fun _ h=>valid_small P h)
  have W:=(widthBar_cont P).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have S:=(energyBar_cont P).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [widthBar_zero P] at W
  rw [energyBar_zero P] at S
  constructor
  · apply W.congr'
    filter_upwards [B,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s V Sp
    change 0<s at Sp
    rw [endpoint_width P V]
    field_simp [Sp.ne']
  · apply S.congr'
    filter_upwards [B,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s V Sp
    change 0<s at Sp
    rw [endpoint_energy P Sp V]
    field_simp [Sp.ne']

theorem real_local_slope:
    Tendsto (fun s:ℝ=>energy P s/width P s) (𝓝[>] (0:ℝ)) (𝓝 (critical P)):=by
  obtain ⟨W,V⟩:=width_energy_limits P
  have w:0<4*P.L^2/J0 P:=by positivity [P.Lp,J0pos P]
  have E:=V.div W w.ne'
  have D:(4*P.T*A P P.R/J0 P)/(4*P.L^2/J0 P)=critical P:=by unfold critical opt;field_simp [P.Lp.ne',(J0pos P).ne'] <;>ring
  rw [D] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s S
  change 0<s at S
  change (energy P s/s)/(width P s/s)=energy P s/width P s
  by_cases W:width P s=0
  · simp [W]
  · field_simp [S.ne',W] <;>ring

theorem local_tilt_limit(E:ℝ):
    Tendsto (fun s:ℝ=>tilt P E s/s) (𝓝[>] (0:ℝ))
      (𝓝 ((4*P.L^2/J0 P)*(critical P-E))):=by
  obtain ⟨W,V⟩:=width_energy_limits P
  have H:=V.sub (W.const_mul E)
  have D:4*P.T*A P P.R/J0 P-E*(4*P.L^2/J0 P)=
      (4*P.L^2/J0 P)*(critical P-E):=by
    unfold critical opt
    field_simp [P.Lp.ne',(J0pos P).ne'] <;>ring
  rw [D] at H
  apply H.congr'
  filter_upwards with s
  unfold tilt
  ring

theorem positive_short_barrier{E:ℝ}(H:E<critical P):
    ∀ᶠ s in 𝓝[>] (0:ℝ),0<tilt P E s:=by
  have V:0<(4*P.L^2/J0 P)*(critical P-E):=by positivity [P.Lp,J0pos P]
  have R:∀ᶠ s in 𝓝[>] (0:ℝ),0<tilt P E s/s:=(local_tilt_limit P E).eventually (Ioi_mem_nhds V)
  filter_upwards [R,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s R S
  change 0<s at S
  exact (div_pos_iff_of_pos_right S).mp R

theorem negative_short_barrier{E:ℝ}(H:critical P<E):
    ∀ᶠ s in 𝓝[>] (0:ℝ),tilt P E s<0:=by
  have V:(4*P.L^2/J0 P)*(critical P-E)<0:=mul_neg_of_pos_of_neg (by positivity [P.Lp,J0pos P]) (sub_neg.mpr H)
  have R:∀ᶠ s in 𝓝[>] (0:ℝ),tilt P E s/s<0:=(local_tilt_limit P E).eventually (Iio_mem_nhds V)
  filter_upwards [R,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s R S
  change 0<s at S
  by_contra! H
  exact (not_lt_of_ge (div_nonneg H S.le)) R

#print axioms real_local_slope
#print axioms positive_short_barrier
#print axioms negative_short_barrier
end AdS5CFT4.Moduli.ThermalSchwinger
