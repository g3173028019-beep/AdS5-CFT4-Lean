import AdS5CFT4.Moduli.D3ShellShearMode
import AdS5CFT4.Moduli.D3FiveTensor
/-! Independently derive the selected actual Einstein shear
difference. The electric five-form parallel stress is isotropic
in its orthonormal worldvolume frame; the trace-free deformation
does not change its volume factor, unlike an arbitrary warp
fluctuation. Other Einstein rows/backreaction are not claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Finset
open scoped BigOperators

def traceFreeOp(A:ℝ→ℝ)(f:Field)(t r:ℝ):ℝ:=
  -exp (2*A r)*ftt f t r+exp (-2*A r)*(frr f t r+5/r*fr f t r)

def ricciDifference(A:ℝ→ℝ)(f:Field)(ε t r:ℝ):ℝ:=
  fiberRicci A (Fdiag A f ε) t r 0/fib (Fdiag A f ε) t r 0-
  fiberRicci A (Fdiag A f ε) t r 1/fib (Fdiag A f ε) t r 1

theorem source_volume_preserved(A:ℝ→ℝ)(f:Field)(ε t r:ℝ):
    exp (-2*A r)*fib (Fdiag A f ε) t r 0*fib (Fdiag A f ε) t r 1*
      fib (Fdiag A f ε) t r 2=exp (-8*A r):=by
  simp [fib,Fdiag,sg,ang,spin]
  rw [←exp_add,←exp_add,←exp_add]
  congr 1;ring

theorem actual_ricci_shear(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(rp:0<r)
    (hA:∀r,0 < r →DifferentiableAt ℝ A r)(hAA:DifferentiableAt ℝ (deriv A) r)
    (hf:∀t r,0 < r →fieldReg f t r)
    (htt:DifferentiableAt ℝ (fun s=>ft f s r) t)(hrr:DifferentiableAt ℝ (fr f t) r):
    ricciDifference A f ε t r= -2*ε*traceFreeOp A f t r:=by
  have hF:=F_regular A f ε hA hf
  have hS(i:Fin 8):secondReg (Fdiag A f ε) t r i:=
    ⟨(second_time_jet A f ε t r i (fun s=>hf s r rp) htt).differentiableAt,
      (second_radial_jet A f ε t r i rp (hf t) hA hAA hrr).differentiableAt⟩
  rw [ricciDifference,true_mixed_ricci A (Fdiag A f ε) t r rp hF (hA r rp) 0 (hS 0),
    true_mixed_ricci A (Fdiag A f ε) t r rp hF (hA r rp) 1 (hS 1)]
  simp only [Fin.sum_univ_two]
  simp_rw [base_inv_zero,base_inv_one,time_trace A f ε t r (hf t r rp),
    radial_trace A f ε t r rp (hf t r rp) (hA r rp),
    selected_time_second A f ε t r _ (fun s=>hf s r rp) htt,
    selected_radial_second A f ε t r _ rp (hf t) hA hAA hrr,
    time_Fpart A f ε t r _ (hf t r rp),
    radial_Fpart A f ε t r _ rp (hf t r rp) (hA r rp)]
  simp [sg,ang,spin,bJet,traceFreeOp]
  ring

open IIB.RR.Multi in
theorem actual_RR_pressure_isotropy(v:Fin 6→ℝ):
    stress v (pi4 1) (pi4 1)=stress v (pi4 2) (pi4 2):=by
  rw [stress_parallel,stress_parallel]
  norm_num [IIB.RR.eta,pi4,Fin.ext_iff]

/-- Selected mixed Einstein difference only. Original worldvolume
spatial diagonal source equality follows from F5 pressure. -/
theorem selected_Einstein_iff(A:ℝ→ℝ)(f:Field)(ε t r:ℝ)(rp:0<r)(en:ε≠0)
    (hA:∀r,0 < r →DifferentiableAt ℝ A r)(hAA:DifferentiableAt ℝ (deriv A) r)
    (hf:∀t r,0 < r →fieldReg f t r)
    (htt:DifferentiableAt ℝ (fun s=>ft f s r) t)(hrr:DifferentiableAt ℝ (fr f t) r)
    (v:Fin 6→ℝ):
    ricciDifference A f ε t r=
      IIB.RR.Multi.stress v (IIB.RR.Multi.pi4 1) (IIB.RR.Multi.pi4 1)-
      IIB.RR.Multi.stress v (IIB.RR.Multi.pi4 2) (IIB.RR.Multi.pi4 2) ↔
      traceFreeOp A f t r=0:=by
  rw [actual_ricci_shear A f ε t r rp hA hAA hf htt hrr,actual_RR_pressure_isotropy v,sub_self]
  exact ⟨fun h=>(mul_eq_zero.mp h).resolve_left (by positivity: -2*ε≠0),fun eq=>by rw [eq,mul_zero]⟩

#print axioms source_volume_preserved
#print axioms actual_ricci_shear
#print axioms actual_RR_pressure_isotropy
#print axioms selected_Einstein_iff
end AdS5CFT4.Moduli.UniformShell.Shear
