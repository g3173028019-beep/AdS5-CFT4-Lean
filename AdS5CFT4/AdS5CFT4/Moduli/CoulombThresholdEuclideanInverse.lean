import AdS5CFT4.Moduli.CoulombThresholdMomentDispersion
import AdS5CFT4.Moduli.CoulombThresholdProbeDispersion
import AdS5CFT4.Moduli.D3ShiftedMomentInverse
/-! Reconstruction of a finite positive mass multiset from measured
successive low-Euclidean-momentum coefficients. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators

def probeMomentResponse{N:ℕ}(g:ℝ)(x:Positions (N+1))(n:ℕ)(q:ℝ):ℝ:=
 ∑ j:Fin N,5*towerResponse (probeMass g x j) n q
def probeMomentClosed{N:ℕ}(g:ℝ)(x:Positions (N+1))(n:ℕ):ℝ:=
 ∑ j:Fin N,5*momentClosed (probeMass g x j) n
lemma probe_tower_limit{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(n:ℕ):
 Tendsto (probeMomentResponse g x n) (𝓝[>]0) (𝓝 (probeMomentClosed g x n)):=by
 exact finite_uv_limit (univ:Finset (Fin N))
  (fun j q=>5*towerResponse (probeMass g x j) n q)
  (fun j=>5*momentClosed (probeMass g x j) n)
  (fun j _=>(tower_response_limit (actual_probe_mass_pos gp x sep j) n).const_mul 5)
lemma probe_tower_base{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame){q:ℝ}(hq:0<q):
 probeSubtractedResponse g x B q/q^2=probeMomentResponse g x 0 q:=by
 rw [actual_probe_subtracted_sum gp x sep B hq.le,sum_div]
 unfold probeMomentResponse
 apply sum_congr rfl;intro j _
 rw [show 5*(∫ s:ℝ,doubleSubtracted (probeMass g x j) q s)/q^2=5*((∫ s:ℝ,doubleSubtracted (probeMass g x j) q s)/q^2) by ring,
  tower_response_zero_order (actual_probe_mass_pos gp x sep j) hq]
lemma probe_tower_recurrence{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(n:ℕ){q:ℝ}(hq:0≤q):
 probeMomentResponse g x n q-probeMomentClosed g x n=(-q)*probeMomentResponse g x (n+1) q:=by
 unfold probeMomentResponse probeMomentClosed
 rw [←sum_sub_distrib,mul_sum]
 apply sum_congr rfl;intro j _
 rw [←mul_sub,tower_response_recurrence (actual_probe_mass_pos gp x sep j) hq]
 ring
/-- Each recursive coefficient depends on the measured response alone. -/
def lowQResidual (R:ℝ→ℝ) : ℕ→ℝ→ℝ
 | 0 => fun q=>R q/q^2
 | n+1 => fun q=>(lowQResidual R n q-limUnder (𝓝[>] (0:ℝ)) (lowQResidual R n))/(-q)
def lowQCoefficient (R:ℝ→ℝ) (n:ℕ):ℝ:=limUnder (𝓝[>] (0:ℝ)) (lowQResidual R n)
theorem actual_probe_residual{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame)(n:ℕ):
 ∀q>0,lowQResidual (probeSubtractedResponse g x B) n q=probeMomentResponse g x n q:=by
 induction n with
 | zero => intro q hq;exact probe_tower_base gp x sep B hq
 | succ n ih =>
   have L:Tendsto (lowQResidual (probeSubtractedResponse g x B) n) (𝓝[>]0) (𝓝 (probeMomentClosed g x n)):=by
    apply (probe_tower_limit gp x sep n).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
    exact (ih q hq).symm
   intro q hq
   rw [lowQResidual]
   dsimp only
   rw [ih q hq,L.limUnder_eq,probe_tower_recurrence gp x sep n hq.le]
   exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr hq.ne')
theorem actual_probe_lowQ_coefficient{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame)(n:ℕ):
 lowQCoefficient (probeSubtractedResponse g x B) n=probeMomentClosed g x n:=by
 have L:Tendsto (lowQResidual (probeSubtractedResponse g x B) n) (𝓝[>]0) (𝓝 (probeMomentClosed g x n)):=by
  apply (probe_tower_limit gp x sep n).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
  exact (actual_probe_residual gp x sep B n q hq).symm
 exact L.limUnder_eq

def probeInverseThreshold{N:ℕ}(g:ℝ)(x:Positions (N+1))(j:Fin N):ℝ:=(4*(probeMass g x j)^2)⁻¹
lemma actual_probe_closed_power{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(n:ℕ):
 probeMomentClosed g x n=(5*towerCoeff n/(16*π^2))*∑j:Fin N,(probeInverseThreshold g x j)^(n+2):=by
 unfold probeMomentClosed
 rw [mul_sum]
 apply sum_congr rfl;intro j _
 unfold momentClosed probeInverseThreshold
 rw [inv_pow]
 have mp:=actual_probe_mass_pos gp x sep j
 field_simp [pi_ne_zero,mp.ne',pow_ne_zero _ (show 4*(probeMass g x j)^2≠0 by positivity)] <;> ring
theorem actual_finite_lowQ_inverse{N:ℕ}{g h:ℝ}(gp:0<g)(hp:0<h)(x y:Positions (N+1))
 (sx:∀a:Fin N,rootD x (probePairIndex a)≠0)(sy:∀a:Fin N,rootD y (probePairIndex a)≠0)
 (B C:RootPair (N+1)→FullScalarFrame)
 (obs:∀k<2*N,lowQCoefficient (probeSubtractedResponse g x B) k=lowQCoefficient (probeSubtractedResponse h y C) k):
 ∃σ:Equiv.Perm (Fin N),∀j,probeMass g x (σ j)=probeMass h y j:=by
 let u:Fin N→ℂ:=fun j=>(probeInverseThreshold g x j:ℂ)
 let v:Fin N→ℂ:=fun j=>(probeInverseThreshold h y j:ℂ)
 have U(j:Fin N):u j≠0:=by
  have H:=actual_probe_mass_pos gp x sx j
  change (probeInverseThreshold g x j:ℂ)≠0
  exact_mod_cast (show probeInverseThreshold g x j≠0 by unfold probeInverseThreshold;positivity)
 have V(j:Fin N):v j≠0:=by
  have H:=actual_probe_mass_pos hp y sy j
  change (probeInverseThreshold h y j:ℂ)≠0
  exact_mod_cast (show probeInverseThreshold h y j≠0 by unfold probeInverseThreshold;positivity)
 have F:∀k<2*N,∑j,u j^(k+2)=∑j,v j^(k+2):=by
  intro k hk
  have E:=obs k hk
  rw [actual_probe_lowQ_coefficient gp x sx B k,actual_probe_lowQ_coefficient hp y sy C k,
   actual_probe_closed_power gp x sx k,actual_probe_closed_power hp y sy k] at E
  have Z:5*towerCoeff k/(16*π^2)≠0:=by have P:=towerCoeff_pos k;positivity
  have Q:=mul_left_cancel₀ Z E
  dsimp [u,v]
  exact_mod_cast Q
 obtain ⟨σ,H⟩:=Multipoles.Tomography.perm_of_shifted_moments u v U V F
 refine ⟨σ,?_⟩;intro j
 have A:probeInverseThreshold g x (σ j)=probeInverseThreshold h y j:=by
  have E:=H j
  dsimp [u,v] at E
  exact_mod_cast E
 unfold probeInverseThreshold at A
 have D:=congrArg (fun t:ℝ=>t⁻¹) A
 simp only [inv_inv] at D
 exact (sq_eq_sq₀ (actual_probe_mass_pos gp x sx (σ j)).le (actual_probe_mass_pos hp y sy j).le).mp (by linarith)
#print axioms actual_probe_lowQ_coefficient
#print axioms actual_finite_lowQ_inverse
end AdS5CFT4.Moduli.CoulombThreshold
