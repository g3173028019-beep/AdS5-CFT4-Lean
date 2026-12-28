import AdS5CFT4.Moduli.D3JostIBP
import AdS5CFT4.Moduli.D3JostEndpoints
import AdS5CFT4.Moduli.D3NearVolterra

/-! The free radial Cauchy pair is now a single certified differential
solution connecting the finite x⁴φ value and the asymptotic plane wave. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Jost
open Complex Real Set Filter
open scoped Topology
def freeV(x:ℝ):ℂ:=phase x*(I*J p x+3*J (1/2) x)/(Z:ℂ)
theorem phase_deriv(x:ℝ):HasDerivAt phase (I*phase x) x:=by
  have h:HasDerivAt (fun z:ℂ↦I*z) I (x:ℂ):=by simpa using (hasDerivAt_id (x:ℂ)).const_mul I
  unfold phase; simpa [mul_comm] using h.cexp.comp_ofReal
theorem waveJet {x:ℝ}(hx:0<x):HasDerivAt freeG (freeV x) x :=by
  have dh:=(phase_deriv x).fun_mul (characteristic_jets hx).1
  have e:freeG=(fun t↦phase t*J p t/(Z:ℂ)):=by funext t;rw [freeG,Jp]
  rw [e]
  exact (dh.div_const (Z:ℂ)).congr_deriv (by unfold freeV;ring)
theorem waveCurv {x:ℝ}(hx:0<x):HasDerivAt freeV (3/(x:ℂ)*freeV x-freeG x) x :=by
  obtain ⟨first,second⟩:=characteristic_jets hx
  have j:=((phase_deriv x).fun_mul ((first.const_mul I).fun_add (second.const_mul 3))).div_const (Z:ℂ)
  apply j.congr_deriv
  have r:=recurrence hx
  have nz:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  have zz:(Z:ℂ)≠0:=by exact_mod_cast positive_Z.ne'
  rw [freeV,freeG,←Jp]
  field_simp
  linear_combination (norm:=ring_nf) 3*phase x*r+
    (x:ℂ)*phase x*J p x*Complex.I_sq
def freeData:Near.Data 0 where
  g:=freeG
  v:=freeV
  d:=fun _ hx↦waveJet hx
  dd:=fun x hx↦by simpa [Near.V] using waveCurv hx

theorem reference_connects:
    Tendsto freeData.g (𝓝[>] 0) (𝓝 freeDatum) ∧
    Tendsto (fun x:ℝ↦freeData.g x/(phase x*((x^p:ℝ):ℂ))) atTop (𝓝 1) ∧
    ‖freeDatum‖^2=8/π :=⟨free_origin,outgoing_amplitude,datum_norm⟩

#print axioms freeData
#print axioms reference_connects
end AdS5CFT4.Moduli.Absorb.Jost
