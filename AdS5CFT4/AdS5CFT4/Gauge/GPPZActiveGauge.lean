import AdS5CFT4.Gauge.GPPZActiveCoefficients
/-! Gauge invariance of the active spin-zero amplitude under actual
radial coordinate pullback of the wall, with rest-frame mode
(nonzero timelike Fourier momentum, no dependence on spatial x_i).
h is the trace of the three transverse normalized metric components,
not the full four-dimensional trace. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZActive
open Real
open AdS5CFT4.Moduli.RGWall.GPPZ

def movedPhi(L u ξ t:ℝ):ℝ:=phi L (u+t*ξ)
def movedSlice(L u ξ t:ℝ):ℝ:=exp (2*warp L (u+t*ξ))/exp (2*warp L u)
def movedTrace(L u ξ t:ℝ):ℝ:=∑_:Fin 3,movedSlice L u ξ t
def invariant(L u scalarFluc transverseTrace:ℝ):ℝ:=scalarFluc+beta L u*transverseTrace

theorem actual_pullback {L u:ℝ}(hl:0<L)(hu:0<u)(ξ:ℝ):
    HasDerivAt (movedPhi L u ξ) (P L u*ξ) 0 ∧
    HasDerivAt (movedTrace L u ξ) (6*D L u*ξ) 0:=by
  have E:HasDerivAt (fun t:ℝ=>u+t*ξ) ξ 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ξ).const_add u
  have B:u+0*ξ=u:=by ring
  constructor
  · exact (phi_jet hl hu).comp_of_eq 0 E B.symm
  · have A:HasDerivAt (movedSlice L u ξ) (2*D L u*ξ) 0:=by
      unfold movedSlice
      have H:=((warp_jet hl hu).comp_of_eq 0 E B.symm).const_mul 2
      apply (H.exp.div_const (exp (2*warp L u))).congr_deriv
      simp only [zero_mul,add_zero,Function.comp_apply]
      field_simp [exp_ne_zero] <;>ring
    unfold movedTrace
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    apply (A.const_mul 3).congr_deriv
    ring

theorem actual_gauge_invariance {L u:ℝ}(hl:0<L)(hu:0<u)(a h ξ:ℝ):
    invariant L u (a+P L u*ξ) (h+6*D L u*ξ)=invariant L u a h:=by
  obtain ⟨_,E⟩:=actual_beta hl hu
  obtain ⟨A,B,_,_⟩:=flow_BPS hl hu
  unfold invariant
  rw [A,B,E]
  ring

theorem pure_radial_gauge {L u:ℝ}(hl:0<L)(hu:0<u)(ξ:ℝ):
    invariant L u (deriv (movedPhi L u ξ) 0) (deriv (movedTrace L u ξ) 0)=0:=by
  rw [(actual_pullback hl hu ξ).1.deriv,(actual_pullback hl hu ξ).2.deriv]
  simpa [invariant] using actual_gauge_invariance hl hu 0 0 ξ
#print axioms actual_pullback
#print axioms actual_gauge_invariance
#print axioms pure_radial_gauge
end AdS5CFT4.Gauge.GPPZActive
