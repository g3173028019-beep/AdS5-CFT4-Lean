import AdS5CFT4.Gauge.BulkSoundWard
import AdS5CFT4.Moduli.D3BoundaryFluid

/-! # Normalizable acoustic energy from the renormalized cutoff metric
The signs match the equilibrium stress (-K_ij+(K-3/L)γ_ij)/(8πG).
The normal is outward, nᵘ=−2u√f/L, and both variations of the trace
(inverse metric and extrinsic curvature) are kept. An arbitrary finite
coefficient of the intrinsic Einstein counterterm gives the same normalizable
readout. No identification of finite source contact terms is required. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Filter Set Ix
open AdS5CFT4.Moduli.Black
open scoped Topology

def sliceEinTT (w q u:ℂ) (s:SJet) := intrinsic w q u s t t-
  cov u t*(sum4 fun a=>vi u a*intrinsic w q u s a a)/2

theorem intrinsic_tt {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s:SJet) :
    sliceEinTT w q u s=q^2*f u*s.aa/2 := by
  simp [sliceEinTT,intrinsic,sum4,vi,cov,H,amp,freq]
  field_simp [hu,hf];unfold f;ring_nf;simp only [I_sq];ring

/-- Divide the covariant boundary-stress component by H⁴/(8πG₅L⁵),
including the boundary conformal rescaling of the cutoff tensor. -/
def cutTT (w q u y ct:ℂ) (s d:SJet) := y*H1 u s d t t+
  (-2*u*y*traceU u-3)*H u s t t/u+
  (-2*u*y*varTr u s d)*cov u t/u+ct*sliceEinTT w q u s/u

def cutReg (_w q u y ct:ℂ) (a v:SJet) := y*(-(1+u^2)*a.tt+f u*v.tt)+
  (4*y+2*u^2*y/f u-3)*f u*a.tt+y*f u*(-v.tt+v.zz+v.aa)+ct*q^2*f u*u*a.aa/2

theorem cut_normal {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q y ct:ℂ) (a v:SJet) :
    cutTT w q u y ct (scale (u^2) a) (scale u v)=cutReg w q u y ct a v := by
  unfold cutTT;rw [intrinsic_tt hu hf];simp [cutReg,traceU,sum4,kU,varTr,vi,cov,U,H1,H,amp,scale]
  field_simp [hu,hf];unfold f;ring

def soundCutEnergy (L H G :ℝ) (w q ct:ℂ) (a v:ℝ→Fin 4→ℂ) (u:ℝ) :=
  ((H^4/(8*Real.pi*G*L^5):ℝ):ℂ)*
  cutTT w q u (Real.sqrt (1-u^2)) ct (scale ((u:ℂ)^2) (pack (a u))) (scale u (pack (v u)))

/-- Genuine Brown–York normalizable energy readout with background enthalpy
fixed independently by the unperturbed cutoff limits. -/
theorem by_energy {w q:ℂ} {a v:ℝ→Fin 4→ℂ} {A:SJet} (L H G:ℝ) (ct:ℂ)
    (ha:Tendsto a (𝓝[>] 0) (𝓝 (components A))) (hv:Tendsto v (𝓝[>] 0) (𝓝 (components (scale 2 A))))
    (on : ∀ᶠ u:ℝ in 𝓝[>] 0, ham w q u (scale ((u:ℂ)^2) (pack (a u))) (scale u (pack (v u)))=0 ∧
        ∀i,constraint w q u (scale ((u:ℂ)^2) (pack (a u))) (scale u (pack (v u))) i=0) :
    Tendsto (soundCutEnergy L H G w q ct a v) (𝓝[>] 0) (𝓝 (((energy L H G+pressure L H G:ℝ):ℂ)*A.tt)) := by
  obtain ⟨tr,_,_⟩:=uv_ward ha hv on
  let F:ℝ→UVPars:=fun u=>(u,a u,v u)
  let pt:UVPars:=(0,components A,components (scale 2 A))
  let J (p:UVPars):=cutReg w q p.1 (Real.sqrt (1-p.1^2)) ct (pack p.2.1) (pack p.2.2)
  have C:ContinuousAt J pt:=by unfold J cutReg f pack;fun_prop (disch:=norm_num [pt])
  have T:Tendsto F (𝓝[>] 0) (𝓝 pt):=(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (ha.prodMk_nhds hv)
  have tt:J pt=2*A.tt := by norm_num [J,pt,cutReg,f,components,scale,pack];linear_combination -2*tr
  have B:=tendsto_const_nhds (x:=((H^4/(8*Real.pi*G*L^5):ℝ):ℂ)) |>.mul (C.tendsto.comp T)
  rw [tt,show ((H^4/(8*Real.pi*G*L^5):ℝ):ℂ)*(2*A.tt)=((energy L H G+pressure L H G:ℝ):ℂ)*A.tt by
    unfold energy pressure;push_cast;ring] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one:(0:ℝ)<1))] with u l h
  change 0<u at l;change u<1 at h
  have n : (u:ℂ)≠0 := ofReal_ne_zero.mpr l.ne'
  have nf:f (u:ℂ)≠0 := by unfold f;exact_mod_cast (show 1-u^2≠0 by nlinarith [mul_pos (sub_pos.mpr h) (show 0<1+u by linarith)])
  unfold soundCutEnergy
  rw [cut_normal n nf]
  rfl
#print axioms by_energy
end AdS5CFT4.Gauge.BulkSound.Raw
