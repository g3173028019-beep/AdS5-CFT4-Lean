import AdS5CFT4.Moduli.D3ClusterDictionary
import AdS5CFT4.Moduli.D3ProbeQuartic

/-! A single separated D3 probe in the *full* nonperiodic many-stack
geometry. Keep actual H in the DBI determinants; subtract the independent
flat DBI term for the pure interaction at small magnetic field or
transverse velocity. Individual masses are given by the original
scalar Hessian/displacement dictionary, not a fitted single radius. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Filter Set
open scoped Topology BigOperators
open Probe4

def rootM (p q:RealSix):ℝ:=Real.sqrt (massSq (p-q))
theorem rootM_pos {p q:RealSix}(ne:p≠q):0<rootM p q:=by
  apply Real.sqrt_pos.mpr
  apply lt_of_le_of_ne
  · exact sum_nonneg (fun _ _=>sq_nonneg _)
  · exact (massSq_ne_of_nonzero (sub_ne_zero.mpr ne)).symm

theorem brane_distance {α:ℝ}(ap:0<α)(p q:RealSix):
    ‖branePosition α p-branePosition α q‖=stringScale α*rootM p q:=by
  rw [branePosition,branePosition,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (stringScale_pos ap)]
  congr 1
  unfold rootM
  rw [←Real.sqrt_sq (norm_nonneg (scalarCoordinates p-scalarCoordinates q)),
      EuclideanSpace.real_norm_sq_eq]
  rfl

def probeH {K:ℕ}(gs α:ℝ)(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix):ℝ:=
    multiWarp 1 (fun i=>branePosition α (v i)) (fun i=>d3Charge gs α (m i)) (branePosition α p)

theorem probeH_pos {K:ℕ}{gs α:ℝ}(gp:0<gs)(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix):
    0<probeH gs α m v p:=by
  unfold probeH multiWarp
  exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _=>by unfold d3Charge;positivity)

def probeMagDiff {K:ℕ}(gs α:ℝ)(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(B:ℝ):ℝ:=
    magLag (tension3 gs α) (probeH gs α m v p) (stringScale α*B)-
    magLag (tension3 gs α) 1 (stringScale α*B)
def probeVelDiff {K:ℕ}(gs α:ℝ)(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(b:ℝ):ℝ:=
    velLag (tension3 gs α) (probeH gs α m v p) (stringScale α*b)-
    velLag (tension3 gs α) 1 (stringScale α*b)

theorem physical_probe_coeff {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    tension3 gs α*(probeH gs α m v p-1)*(stringScale α)^4/8 =
      ∑i:Fin K,(m i:ℝ)/(16*Real.pi^2*(rootM p (v i))^4):=by
  unfold probeH multiWarp
  rw [add_sub_cancel_left,mul_sum,sum_mul,sum_div]
  apply sum_congr rfl
  intro i _
  rw [brane_distance ap]
  have M:=rootM_pos (reg i)
  unfold tension3 d3Charge stringScale
  field_simp [gp.ne',ap.ne',M.ne',Real.pi_ne_zero]
  <;>ring

private theorem finite_field_scaling {T h:ℝ}(hh:0<h)(k σ:ℝ):
    Tendsto (fun b:ℝ=>((T/h*(1-Real.sqrt (1+σ*h*(k*b)^2)))-
      T*(1-Real.sqrt (1+σ*(k*b)^2)))/b^4) (𝓝[≠]0) (𝓝 (T*(h-1)*σ^2*k^4/8)):=by
  have A:=quartic_ratio T h (σ*k^2) hh
  have B:=quartic_ratio T 1 (σ*k^2) (by norm_num)
  convert A.sub B using 1
  · funext b
    simp only [Pi.sub_apply,div_one,one_mul,mul_one]
    rw [show σ*h*(k*b)^2=σ*k^2*h*b^2 by ring,show σ*(k*b)^2=σ*k^2*b^2 by ring]
    ring
  · ring

theorem actual_multistack_quartic {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    Tendsto (fun B=>probeMagDiff gs α m v p B/B^4) (𝓝[≠]0)
      (𝓝 (∑i:Fin K,(m i:ℝ)/(16*Real.pi^2*(rootM p (v i))^4))) ∧
    Tendsto (fun b=>probeVelDiff gs α m v p b/b^4) (𝓝[≠]0)
      (𝓝 (∑i:Fin K,(m i:ℝ)/(16*Real.pi^2*(rootM p (v i))^4))):=by
  let H:=probeH gs α m v p
  have Hp:=probeH_pos gp (α:=α) m v p
  have M:=finite_field_scaling (T:=tension3 gs α) Hp (stringScale α) 1
  have V:=finite_field_scaling (T:=tension3 gs α) Hp (stringScale α) (-1)
  simp only [one_pow,neg_one_sq,mul_one,one_mul,neg_one_mul,physical_probe_coeff gp ap m v p reg] at M V
  constructor
  · apply M.congr;intro b
    rw [probeMagDiff,(lagrangians Hp ..).1,(lagrangians (by norm_num:0<(1:ℝ)) ..).1];simp
  · apply V.congr;intro b
    rw [probeVelDiff,(lagrangians Hp ..).2,(lagrangians (by norm_num:0<(1:ℝ)) ..).2]
    simp [sub_eq_add_neg]

#print axioms brane_distance
#print axioms physical_probe_coeff
#print axioms actual_multistack_quartic
end AdS5CFT4.Moduli.Multi
