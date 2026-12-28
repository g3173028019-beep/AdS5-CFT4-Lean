import AdS5CFT4.Gauge.KKNonlinearTMetricLinear
import AdS5CFT4.Moduli.D3Newton
/-! Pointwise cancellation of the actual warped block-volume
against the original exterior Ricci principal coefficient.
The ordinary S5 integral has the same independent 5d Newton
normalization for arbitrary positive Δ and measured det K=Δ.
The generic scalar cofactor supplies this determinant for the
actual unimodular T uplift. No warp-gradient identity assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli MeasureTheory Matrix Real
open scoped BigOperators

def principalEH(L G10:ℝ)(g K:BMat)(Δ:ℝ)(C:Matrix T X ℝ)
    (D:Dι Total)(E:Eι Total)(F:ExtSecond):ℝ:=
  let G:=warpedBlock g K Δ L C
  sqrt |G.det| /(16*π*G10)*
    (scalarRicci G D (fun a b=>E a b+embedHess (sqrt Δ) F a b)-scalarRicci G D E)

theorem actual_EH_density_independent(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hΔ:0<Δ)(hK:K.det=Δ)
    {L:ℝ}(hL:0<L)(G10:ℝ)(C:Matrix T X ℝ)
    (D:Dι Total)(E:Eι Total)(F:ExtSecond):
    principalEH L G10 g K Δ C D E F=L^5/(16*π*G10)*sqrt |g.det| *principal g⁻¹ F:=by
  have J:=actual_EH_principal_warp_cancel g K hg hΔ hK hL C D E F
  unfold principalEH
  dsimp
  calc _=(sqrt |(warpedBlock g K Δ L C).det| *
      (scalarRicci (warpedBlock g K Δ L C) D (fun a b=>E a b+embedHess (sqrt Δ) F a b)-
      scalarRicci (warpedBlock g K Δ L C) D E))/(16*π*G10):=by ring
       _=_:=by rw [J];ring

theorem actual_full_angular_EH_principal {L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
    (red:EHZeroModeMatches L G10 G5)(g:BMat)(hg:g.det≠0)(F:ExtSecond)
    (K:FiveSphere→BMat)(Δ:FiveSphere→ℝ)(C:FiveSphere→Matrix T X ℝ)
    (D:FiveSphere→Dι Total)(E:FiveSphere→Eι Total)
    (hp:∀ω,0<Δ ω)(hK:∀ω,(K ω).det=Δ ω):
    (∫ω:FiveSphere,principalEH L G10 g (K ω) (Δ ω) (C ω) (D ω) (E ω) F ∂sphereMeasure)=
      sqrt |g.det| /(16*π*G5)*principal g⁻¹ F:=by
  have H:(fun ω:FiveSphere=>principalEH L G10 g (K ω) (Δ ω) (C ω) (D ω) (E ω) F)=
      fun _=>L^5/(16*π*G10)*sqrt |g.det| *principal g⁻¹ F:=by
    funext ω
    exact actual_EH_density_independent g (K ω) hg (hp ω) (hK ω) hL G10 (C ω) (D ω) (E ω) F
  rw [H,integral_const,smul_eq_mul,fiveSphere_area,(EHZeroMode_iff_newton hL h10 h5).mp red]
  field_simp [hL.ne',h10.ne',pi_ne_zero]
  <;>ring
#print axioms actual_EH_density_independent
#print axioms actual_full_angular_EH_principal
end AdS5CFT4.Gauge.KKNonAbelian
