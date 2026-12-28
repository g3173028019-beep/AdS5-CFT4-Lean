import AdS5CFT4.Localization.LiftedCartesian
import AdS5CFT4.Localization.LiftedRadialMean
/-! # How the physical lifted-fermion insertions scale and project
At N=m+3, keep the full microscopic finite-rank source derivatives and
then take N→∞ at fixed ρ. Factor out the stripped linear-source convention
4ρ√N per insertion. Arbitrary bounded continuous angular tests are allowed
(and the algebraic disintegration holds for any separately defined test). -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LiftedMeasured
open AdS5CFT4.Moduli DInstantonProduct LiftedFermions LiftedCartesian InstantonChiRadial
open InstantonJointShell LiftedInverseRadius
def V₁ (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (ν:FiveSphere):=mixed n ρ G (fun x ↦one n x ν.val)/(4*ρ*√(N n))
def V₂ (n:ℕ) (ρ:ℝ) (G:FiveSphere→ℝ) (ν:FiveSphere):=mixed n ρ G (fun x ↦traceless n x ν)/(16*ρ^2*N n)
private theorem mulE (n:ℕ) (ρ k:ℝ) (F:ℝ→ℝ):
    expect n ρ (fun r ↦k*F r)=k*expect n ρ F := by
  unfold expect;simp_rw [mul_assoc k,integral_const_mul];ring
theorem vector {ρ:ℝ} (h:0<ρ) (n:ℕ) (G:FiveSphere→ℝ) (ν:FiveSphere):
    V₁ n ρ G ν=((n:ℝ)/N n)*expect n ρ (invR n ρ)*angle (fun ω ↦G ω*cosAngle ω ν) := by
  have N0:0<N n:=by unfold N;positivity
  have S0:=sqrt_pos.mpr N0
  have E (r:ℝ):4*n/r=(4*n*ρ/√(N n))*invR n ρ r := by
    unfold invR;field_simp [h.ne',S0.ne'] <;>ring
  rw [V₁,one_wave];simp_rw [E,mulE]
  calc _=(4*n*ρ/√(N n)/(4*ρ*√(N n)))*expect n ρ (invR n ρ)*angle (fun ω ↦G ω*cosAngle ω ν) := by ring
       _=_:=by congr 2;field_simp [h.ne',S0.ne',N0.ne'];rw [Real.sq_sqrt N0.le]
theorem quadrupole {ρ:ℝ} (h:0<ρ) (m:ℕ) (G:FiveSphere→ℝ) (ν:FiveSphere):
    V₂ (m+1) ρ G ν=((m+1:ℝ)/(m+3))*((m+1/2)/(m+2))*angle (fun ω ↦G ω*(cosAngle ω ν^2-1/6)) := by
  rw [V₂,two_wave]
  have E (r:ℝ) :4*((m+1:ℕ):ℝ)*(4*((m+1:ℕ):ℝ)-2)/r^2=(4*((m+1:ℕ):ℝ)*(4*((m+1:ℕ):ℝ)-2))*(1/r^2):=by ring
  simp_rw [E,mulE];rw [inv_sq h];unfold N;push_cast;field_simp (disch:=positivity) <;>ring
private theorem R (a b:ℝ):
    Tendsto (fun m:ℕ ↦1-b/((m:ℝ)+a)) atTop (𝓝 1) := by
  have A:Tendsto (fun m:ℕ ↦(m:ℝ)+a) atTop atTop:=(tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add tendsto_const_nhds
  have B:Tendsto (fun m:ℕ ↦b/((m:ℝ)+a)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop A
  have H:Tendsto (fun _ :ℕ ↦(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  simpa using H.sub B
theorem large {ρ:ℝ} (h:0<ρ) (G:FiveSphere→ℝ) (ν:FiveSphere):
    Tendsto (fun m:ℕ ↦V₁ (m+1) ρ G ν) atTop (𝓝 (angle (fun ω ↦G ω*cosAngle ω ν))) ∧
    Tendsto (fun m:ℕ ↦V₂ (m+1) ρ G ν) atTop (𝓝 (angle (fun ω ↦G ω*(cosAngle ω ν^2-1/6)))) := by
  have A:Tendsto (fun m:ℕ ↦((m:ℝ)+1)/(m+3)) atTop (𝓝 1):=by
    apply (R 3 2).congr;intro m;field_simp (disch:=positivity);ring
  have B:Tendsto (fun m:ℕ ↦((m:ℝ)+1/2)/(m+2)) atTop (𝓝 1):=by
    apply (R 2 (3/2)).congr;intro m;field_simp (disch:=positivity);ring
  constructor
  · have E:=(A.mul (LiftedRadialMean.limit h)).mul_const (angle (fun ω ↦G ω*cosAngle ω ν))
    simp only [one_mul] at E
    apply E.congr;intro m;rw [vector h];unfold N;push_cast;ring
  · simp_rw [quadrupole h];simpa using (A.mul B).mul_const (angle (fun ω ↦G ω*(cosAngle ω ν^2-1/6)))
#print axioms quadrupole
#print axioms large
end AdS5CFT4.Localization.LiftedMeasured

