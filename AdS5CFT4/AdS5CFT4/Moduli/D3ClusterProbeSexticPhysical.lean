import AdS5CFT4.Moduli.D3ClusterProbeGeometry
import AdS5CFT4.Moduli.D3ClusterProbeSextic

/-! Absolute sextic from the original multicentre warp and actual
finite-colour W masses. Nonlinear DBI powers cannot be treated as
separate pair contributions after the successful quartic matching. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Filter Set Real
open scoped Topology BigOperators
open Probe4

def stackResidue {K:ℕ}(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(i:Fin K):ℝ:=
    (m i:ℝ)/(rootM p (v i))^4
def sourceSum {K:ℕ}(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix):ℝ:=
    ∑i,stackResidue m v p i

theorem actual_probe_warp {K:ℕ}{gs α:ℝ}(ap:0<α)(m:Fin K→ℕ)
    (v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    probeH gs α m v p=1+gs/(4*π^3*α^2)*sourceSum m v p:=by
  unfold probeH multiWarp sourceSum
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [brane_distance ap]
  have M:=rootM_pos (reg i)
  unfold d3Charge stringScale stackResidue
  field_simp [M.ne',ap.ne',Real.pi_ne_zero]
  <;>ring

def coeff4 (U:ℝ):ℝ:=U/(16*π^2)
def coeff6 (gs α U:ℝ):ℝ:=α^2*U/4+gs*U^2/(32*π^3)

theorem actual_coeff4 {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    tension3 gs α*(probeH gs α m v p-1)*(stringScale α)^4/8=coeff4 (sourceSum m v p):=by
  rw [physical_probe_coeff gp ap m v p reg]
  unfold coeff4 sourceSum
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  unfold stackResidue
  ring

theorem actual_coeff6 {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    tension3 gs α*((probeH gs α m v p)^2-1)*(stringScale α)^6/16=coeff6 gs α (sourceSum m v p):=by
  rw [actual_probe_warp ap m v p reg]
  unfold tension3 stringScale coeff6
  field_simp [gp.ne',ap.ne',Real.pi_ne_zero]
  <;>ring

theorem actual_many_centre_sextic {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    Tendsto (fun B=>(probeMagDiff gs α m v p B-coeff4 (sourceSum m v p)*B^4)/B^6)
      (𝓝[≠]0) (𝓝 (-coeff6 gs α (sourceSum m v p))) ∧
    Tendsto (fun b=>(probeVelDiff gs α m v p b-coeff4 (sourceSum m v p)*b^4)/b^6)
      (𝓝[≠]0) (𝓝 (coeff6 gs α (sourceSum m v p))):=by
  have e:=true_flat_sextic (probeH_pos gp (α:=α) m v p) (tension3 gs α) (stringScale α)
  have C:=actual_coeff4 gp ap m v p reg
  have D:=actual_coeff6 gp ap m v p reg
  constructor
  · convert e.1 using 1
    · funext b
      unfold probeMagDiff
      rw [←C];ring
    · congr 1;rw [←D];ring
  · convert e.2 using 1
    · funext b
      unfold probeVelDiff
      rw [←C];ring
    · rw [D]

theorem decoupled_centre_sextic (gs U:ℝ):
    Tendsto (fun α=>coeff6 gs α U) (𝓝[>]0) (𝓝 (gs*U^2/(32*π^3))):=by
  have c:ContinuousAt (fun α=>coeff6 gs α U) 0:=by unfold coeff6;fun_prop
  simpa [coeff6] using c.continuousWithinAt.tendsto (s:=Ioi 0)

#print axioms actual_probe_warp
#print axioms actual_many_centre_sextic
#print axioms decoupled_centre_sextic
end AdS5CFT4.Moduli.Multi
