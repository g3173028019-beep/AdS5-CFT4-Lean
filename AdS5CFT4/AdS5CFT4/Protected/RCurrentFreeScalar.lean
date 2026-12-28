import AdS5CFT4.Protected.MaxwellSourceBoundary
/-! # Free charged-scalar contribution to the four-dimensional R-current norm
j=φ₁∂φ₂−φ₂∂φ₁. Two ordinary oriented Wick pairings from each term give
−2G∂ᵢ∂ⱼG+2∂ᵢG∂ⱼG. The scalar Green function is the canonically normalized
massless E⁴ one. Every derivative is taken on separated actual coordinates. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.RCurrent
open Real Filter MaxwellSource
open scoped Topology
def Cφ:ℝ:=(4*π^2)⁻¹
def G (x:E4):=Cφ/‖x‖^2
def diff (f:E4→ℝ) (x:E4) (i:Idx):=deriv (fun t=>f (x+step i t)) 0
def gradG (x:E4) (i:Idx):= -2*Cφ*x i/‖x‖^4

private lemma magPath (x:E4) (i:Idx) (t:ℝ):‖x+step i t‖^2=‖x‖^2+2*x i*t+t^2:=by
  simpa [dist_eq_norm] using step_dist i t x 0
private lemma magD (x:E4) (i:Idx):HasDerivAt (fun t=>‖x+step i t‖^2) (2*x i) 0:=by
  simp_rw [magPath];convert (((hasDerivAt_id (0:ℝ)).const_mul (2*x i)).const_add (‖x‖^2)).add (hasDerivAt_pow 2 0) using 1 <;> first | rfl | simp

lemma true_grad {x:E4} (hx:x≠0) (i:Idx):diff G x i=gradG x i:=by
  have D:‖x‖≠0:=norm_ne_zero_iff.mpr hx
  have H:=(hasDerivAt_const (0:ℝ) Cφ).div (magD x i) (by simpa [magPath] using pow_ne_zero 2 D)
  unfold diff;rw [show deriv (fun t=>G (x+step i t)) 0=_ from H.deriv];unfold gradG
  simp [magPath];ring

lemma true_hess {x:E4} (hx:x≠0) (i j:Idx):diff (fun u=>diff G u i) x j=
    -2*Cφ*eta i j/‖x‖^4+8*Cφ*x i*x j/‖x‖^6:=by
  have D:‖x‖≠0:=norm_ne_zero_iff.mpr hx
  have pos0:∀ᶠ t in 𝓝 (0:ℝ),0<‖x+step j t‖^2:=(magD x j).continuousAt.eventually (by simpa [magPath] using (lt_mem_nhds (sq_pos_of_ne_zero D)))
  have Gm:(fun t=>diff G (x+step j t) i)=ᶠ[𝓝 0] fun t=>gradG (x+step j t) i:=
    pos0.mono fun t h=>true_grad (by intro e;simp [e] at h) i
  have step_i (t:ℝ):(x+step j t) i=x i+eta i j*t:=by
    by_cases H:i=j
    · subst j;simp [step,eta,PiLp.add_apply]
    · simp [step,eta,PiLp.add_apply,EuclideanSpace.single,PiLp.single_apply,H,Ne.symm H]
  have coordD:HasDerivAt (fun t=>(x+step j t) i) (eta i j) 0:=by
    simp_rw [step_i];convert (((hasDerivAt_id (0:ℝ)).const_mul (eta i j)).const_add (x i)) using 1 <;> first | rfl | simp
  have H:=(coordD.const_mul (-2*Cφ)).div ((magD x j).pow 2) (by simpa [magPath] using pow_ne_zero 4 D)
  change deriv (fun t=>diff G (x+step j t) i) 0=_
  rw [Gm.deriv_eq]
  have E:(fun t=>gradG (x+step j t) i)=fun t=>-2*Cφ*((x+step j t) i)/(‖x+step j t‖^2)^2:=by funext;unfold gradG;ring
  rw [E,show deriv (fun t=>-2*Cφ*((x+step j t) i)/(‖x+step j t‖^2)^2) 0=_ from H.deriv]
  simp only [Pi.pow_apply,magPath,step_i,mul_zero,add_zero,zero_pow (by decide:(2:ℕ)≠0)];norm_num
  field_simp [D] <;> ring

def scalarWick (x:E4) (i j:Idx):= -2*G x*diff (fun u=>diff G u i) x j+2*diff G x i*diff G x j

theorem scalar_current {x:E4} (hx:x≠0) (i j:Idx):scalarWick x i j=
    (1/(4*π^4))*twoPoint x 0 i j:=by
  have D:‖x‖≠0:=norm_ne_zero_iff.mpr hx
  rw [scalarWick,true_hess hx,true_grad hx,true_grad hx];unfold G gradG Cφ twoPoint I2;simp [dist_eq_norm]
  field_simp [pi_ne_zero,D] <;> ring
end AdS5CFT4.Protected.Witten.RCurrent
#print axioms AdS5CFT4.Protected.Witten.RCurrent.scalar_current
