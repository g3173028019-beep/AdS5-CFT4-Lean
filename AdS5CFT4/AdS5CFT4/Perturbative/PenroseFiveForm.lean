import AdS5CFT4.Moduli.D3IIBBackground
import AdS5CFT4.Perturbative.D3BMNLimit
import AdS5CFT4.Perturbative.SharedSlope
import Mathlib.Analysis.Matrix.Normed
/-! # Reconstructed RR five-form Penrose limit from the canonical D3 source.
Global orthonormal time/circle frames have L coshρ dt and L cos y dψ.
Radial transverse frame lengths are L dρ,L dy, and three angular lengths
are L sinhρ and L sin y. In a regular angular tangent frame these factors
are literal. Use ρ=e r, y=e R, t=x⁺+e² x⁻/2, ψ=x⁺−e² x⁻/2, L=1/e.
All five columns are arbitrary tangent vectors, not just selected components.
The relative volume sign is the D3RRHodge orientation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWaveFlux
open Matrix Real Filter Set AdS5CFT4.Moduli.IIB
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
abbrev Five:=Fin 5→PPWave.Tangent
def arcA (e r:ℝ):ℝ:=Real.sinh (e*r)/e
def arcS (e r:ℝ):ℝ:=Real.sin (e*r)/e
def angularA (e r:ℝ) (i:Fin 4):ℝ:=if i=0 then 1 else arcA e r
def angularS (e r:ℝ) (i:Fin 4):ℝ:=if i=0 then 1 else arcS e r
def aFrame (e r:ℝ) (v:Five):Matrix (Fin 5) (Fin 5) ℝ:=
  fun i j=>Fin.cases (Real.cosh (e*r)*((v j).plus+e^2*(v j).minus/2))
    (fun k:Fin 4=>angularA e r k*(v j).transverse (Fin.castLE (by decide:4≤8) k)) i
def sFrame (e r:ℝ) (v:Five):Matrix (Fin 5) (Fin 5) ℝ:=
  fun i j=>Fin.cases (Real.cos (e*r)*((v j).plus-e^2*(v j).minus/2))
    (fun k:Fin 4=>angularS e r k*(v j).transverse ⟨4+k.val,by omega⟩) i
def timeScale (e:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=Matrix.diagonal (fun i=>if i=0 then e⁻¹ else 1)
def actualPull (gs e rA rS radial:ℝ) (v:Five):ℝ:=
  magneticDensity gs e⁻¹ radial*((timeScale e*sFrame e rS v).det-(timeScale e*aFrame e rA v).det)
theorem scale_det (e:ℝ):(timeScale e).det=e⁻¹:=by
  rw [timeScale,Matrix.det_diagonal];simp
theorem actual_frame_flux {gs e radial:ℝ} (G:0<gs) (E:0<e) (R:0<radial) (a b:ℝ) (v:Five):
    actualPull gs e a b radial v=4*((sFrame e b v).det-(aFrame e a v).det):=by
  rw [actualPull,magnetic_density G (inv_pos.mpr E) R,Matrix.det_mul,Matrix.det_mul,scale_det]
  field_simp [E.ne'] <;>ring
def aLimit (r:ℝ) (v:Five):Matrix (Fin 5) (Fin 5) ℝ:=
  fun i j=>Fin.cases ((v j).plus) (fun k:Fin 4=>(if k=0 then 1 else r)*(v j).transverse (Fin.castLE (by decide:4≤8) k)) i
def sLimit (r:ℝ) (v:Five):Matrix (Fin 5) (Fin 5) ℝ:=
  fun i j=>Fin.cases ((v j).plus) (fun k:Fin 4=>(if k=0 then 1 else r)*(v j).transverse ⟨4+k.val,by omega⟩) i
theorem arc_lim (r:ℝ):
    Tendsto (fun e=>arcA e r) (𝓝[>]0) (𝓝 r) ∧ Tendsto (fun e=>arcS e r) (𝓝[>]0) (𝓝 r):=by
  have D:=((hasDerivAt_id' (0:ℝ)).const_mul r)
  constructor
  · apply SharedSlope.slope_pos
    · simpa [arcA,mul_comm] using D.sinh
    · simp
  · apply SharedSlope.slope_pos
    · simpa [arcS,mul_comm] using D.sin
    · simp
theorem frame_lim (r:ℝ) (v:Five):
    Tendsto (fun e=>aFrame e r v) (𝓝[>]0) (𝓝 (aLimit r v)) ∧
    Tendsto (fun e=>sFrame e r v) (𝓝[>]0) (𝓝 (sLimit r v)):=by
  have E:Tendsto (fun e:ℝ=>e) (𝓝[>]0) (𝓝 0):=nhdsWithin_le_nhds
  have E2:=E.pow 2
  have A:=((Real.continuous_cosh.continuousAt.tendsto.comp (E.mul_const r)))
  have B:=((Real.continuous_cos.continuousAt.tendsto.comp (E.mul_const r)))
  simp only [zero_mul,Real.cosh_zero,Real.cos_zero] at A B
  constructor
  · apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j
    refine Fin.cases ?_ (fun k=>?_) i
    · simpa [aFrame,aLimit] using A.mul (tendsto_const_nhds.add ((E2.mul_const (v j).minus).div_const 2))
    · change Tendsto (fun e=>angularA e r k*(v j).transverse (Fin.castLE (by decide:4≤8) k)) _ (𝓝 ((if k=0 then 1 else r)*(v j).transverse (Fin.castLE (by decide:4≤8) k)))
      by_cases K:k=0
      · simp [angularA,K]
      · simpa [angularA,K] using (arc_lim r).1.mul_const ((v j).transverse (Fin.castLE (by decide:4≤8) k))
  · apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j
    refine Fin.cases ?_ (fun k=>?_) i
    · simpa [sFrame,sLimit] using B.mul (tendsto_const_nhds.sub ((E2.mul_const (v j).minus).div_const 2))
    · change Tendsto (fun e=>angularS e r k*(v j).transverse ⟨4+k.val,by omega⟩) _ (𝓝 ((if k=0 then 1 else r)*(v j).transverse ⟨4+k.val,by omega⟩))
      by_cases K:k=0
      · simp [angularS,K]
      · simpa [angularS,K] using (arc_lim r).2.mul_const ((v j).transverse ⟨4+k.val,by omega⟩)
set_option maxRecDepth 2048 in
theorem independent_RR_limit {gs radial:ℝ} (G:0<gs) (R:0<radial) (a b:ℝ) (v:Five):
    Tendsto (fun e=>actualPull gs e a b radial v) (𝓝[>]0)
      (𝓝 (4*((sLimit b v).det-(aLimit a v).det))):=by
  have C:Continuous (fun M:Matrix (Fin 5) (Fin 5) ℝ=>M.det):=continuous_id.matrix_det
  have A:Tendsto (fun e:ℝ=>(aFrame e a v).det) (𝓝[>]0) (𝓝 (aLimit a v).det):=
    C.continuousAt.tendsto.comp (frame_lim a v).1
  have B:Tendsto (fun e:ℝ=>(sFrame e b v).det) (𝓝[>]0) (𝓝 (sLimit b v).det):=
    C.continuousAt.tendsto.comp (frame_lim b v).2
  have H:Tendsto (fun e:ℝ=>4*((sFrame e b v).det-(aFrame e a v).det)) (𝓝[>]0)
       (𝓝 (4*((sLimit b v).det-(aLimit a v).det))):=(B.sub A).const_mul 4
  have V:(fun e:ℝ=>4*((sFrame e b v).det-(aFrame e a v).det))=ᶠ[𝓝[>]0] fun e=>actualPull gs e a b radial v:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
    exact (actual_frame_flux G (show 0<e from E) R a b v).symm
  exact H.congr' V
end AdS5CFT4.Perturbative.PPWaveFlux
#print axioms AdS5CFT4.Perturbative.PPWaveFlux.independent_RR_limit
