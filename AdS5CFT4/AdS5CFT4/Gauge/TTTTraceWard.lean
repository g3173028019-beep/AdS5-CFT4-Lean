import AdS5CFT4.Gauge.TTTTraceCurvature
import AdS5CFT4.Protected.PBHSecondCoefficient
/-! Local parity-even trace Ward for two actual TT perturbations.
The prior independent Einstein FG anomaly trace with □R removed
is the physical renormalized-action input. We evaluate its true
curvature coefficients and connect the Weyl insertion to the
already derived true PBH FG source. No complete nonlocal trace
three-point tensor or finite-N quantum anomaly proof asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Protected.BoundaryTT
open AdS5CFT4.Gauge.GravitonCubic (from_D3_prefactor)
open AdS5CFT4.Gauge.Einstein (BoundaryMatrix ricSq anomaly logResponse FGJet)
open AdS5CFT4.Gauge.RCurrentJJJ (Vec actual_phase_conservation)
open Real Filter Set
open scoped Topology

def traceMixed(a c p q u v:ℝ):ℝ:=
    (c*weylMixed (pHess p u) (qHess q v)-a*eulerMixed (pHess p u) (qHess q v))/(16*π^2)
theorem actual_traceMixed(a c p q u v:ℝ):
    traceMixed a c p q u v=(2*a-c)*p^2*q^2*u*v/(8*π^2):=by
  obtain ⟨H,J⟩:=actual_selected_invariants p q u v
  unfold traceMixed
  rw [H,J]
  ring

def einsteinCentral(L G:ℝ):ℝ:=π*L^3/(8*G)
theorem actual_einstein_traceMixed(L G p q u v:ℝ):
    traceMixed (einsteinCentral L G) (einsteinCentral L G) p q u v=
      cTT L G*p^2*q^2*u*v:=by
  rw [actual_traceMixed]
  unfold einsteinCentral cTT κ
  field_simp [pi_ne_zero]
  <;>ring

theorem actual_Einstein_FG_trace_density(L G S:ℝ)(hG:G≠0)(ric:BoundaryMatrix)(b:FGJet ric):
    logResponse L G b=cTT L G*(ricSq ric-ric.trace^2/3):=by
  rw [AdS5CFT4.Gauge.Einstein.einstein_log_response L G hG S ric]
  unfold anomaly AdS5CFT4.Gauge.Einstein.weylSq AdS5CFT4.Gauge.Einstein.euler4 cTT κ
  field_simp [pi_ne_zero,hG]
  <;>ring

theorem actual_D3_traceMixed {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)(hG:0<G5)(hr:0<r)
    (N:ℕ)(p q u v:ℝ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (reduced:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
    traceMixed (einsteinCentral L G5) (einsteinCentral L G5) p q u v=
      (N:ℝ)^2/(32*π^2)*p^2*q^2*u*v:=by
  rw [actual_einstein_traceMixed]
  unfold cTT κ
  rw [from_D3_prefactor hg ha hl ht hG hr N flux iib reduced]
  ring

def phasedTrace(a c p q u v σ:ℝ)(x:Vec):ℂ:=
    (σ*traceMixed a c p q u v:ℂ)*wavePhase (rvec p q) x*wavePhase (pvec p) x*wavePhase (qvec q) x
theorem actual_local_trace_insertion(L G p q u v σ:ℝ)(x:Vec):
    phasedTrace (einsteinCentral L G) (einsteinCentral L G) p q u v σ x=
      (σ*cTT L G*p^2*q^2*u*v:ℂ):=by
  unfold phasedTrace
  rw [actual_einstein_traceMixed]
  have E:=actual_phase_conservation (pvec p) (qvec q) x
  change wavePhase (rvec p q) x*wavePhase (pvec p) x*wavePhase (qvec q) x=1 at E
  calc _=(σ*cTT L G*p^2*q^2*u*v:ℂ)*
      (wavePhase (rvec p q) x*wavePhase (pvec p) x*wavePhase (qvec q) x):=by push_cast;ring
       _=_:=by rw [E,mul_one]

/-- Actual PBH boundary Weyl-source normalization. Trace insertion
in the renormalized metric response δW=½√g T^ij δg_ij is σ Tᵢⁱ,
rather than a spurious factor of two. This theorem binds the
previously proved true FG-preserving source to its tensor pairing. -/
theorem actual_PBH_trace_pairing (D:AdS5CFT4.Protected.PBH.LocalFG)
    (H:AdS5CFT4.Protected.PBH.GradRegular D)(E:AdS5CFT4.Protected.PBH.FGLimit D)
    (L:ℝ)(hL:0<L)(x:AdS5CFT4.Protected.PBH.X)(T:BoundaryMatrix):
    Tendsto (fun z=> (∑i:Fin 4,∑j:Fin 4,T i j*
      (AdS5CFT4.Protected.PBH.Lie D L z x (.inr i) (.inr j)/AdS5CFT4.Protected.PBH.warp L z))/2)
      (𝓝[>] 0) (𝓝 (D.sigma x*(∑i:Fin 4,∑j:Fin 4,T i j*D.g 0 x i j))) :=by
  have J:=tendsto_finsetSum (Finset.univ:Finset (Fin 4)) (fun i _=>
    tendsto_finsetSum (Finset.univ:Finset (Fin 4)) (fun j _=>
      (AdS5CFT4.Protected.PBH.actual_PBH_boundary D H E L hL x i j).const_mul (T i j)))
  have K:=J.div_const 2
  have A:(∑i:Fin 4,∑j:Fin 4,T i j*(2*D.sigma x*D.g 0 x i j))/2=
      D.sigma x*(∑i:Fin 4,∑j:Fin 4,T i j*D.g 0 x i j):=by
    simp only [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [←A]
  exact K

theorem actual_scaleResponse_jet {p μ:ℝ}(hp:0<p)(hμ:0<μ)(L G:ℝ):
    HasDerivAt (fun t:ℝ=>cTT L G*p^4*log (p/(μ*exp (-t)))) (cTT L G*p^4) 0:=by
  have J:HasDerivAt (fun t:ℝ=>cTT L G*p^4*(log (p/μ)+t)) (cTT L G*p^4) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (log (p/μ))).const_mul (cTT L G*p^4))
  have F:(fun t:ℝ=>cTT L G*p^4*log (p/(μ*exp (-t))))=
      fun t:ℝ=>cTT L G*p^4*(log (p/μ)+t):=by
    funext t
    rw [log_div hp.ne' (mul_ne_zero hμ.ne' (exp_ne_zero _)),log_mul hμ.ne' (exp_ne_zero _),log_exp,
      log_div hp.ne' hμ.ne']
    ring
  rw [F]
  exact J
#print axioms actual_einstein_traceMixed
#print axioms actual_D3_traceMixed
#print axioms actual_local_trace_insertion
#print axioms actual_PBH_trace_pairing
#print axioms actual_scaleResponse_jet
end AdS5CFT4.Gauge.TTTWard
