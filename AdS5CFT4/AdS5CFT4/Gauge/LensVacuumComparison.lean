import AdS5CFT4.Gauge.LensScalarSeries
import AdS5CFT4.Gauge.EguchiEnergy
import AdS5CFT4.Moduli.D3Newton
/-! Independent leading-classical gravity scale and the selected real
conformal scalar zero-holonomy energy. The two answers are deliberately
not identified as the whole N=4 vacuum: thermal spin structures,
Wilson holonomy sectors, the remaining fields and quantum corrections
are separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.LensScalar
open Real
theorem scalar_relative_negative {L:ℝ}(lp:0<L){p:ℕ}(pp:2≤p):
    vacuumZeta L p-vacuumZeta L 1/p<0:=by
  rw [subtract_same_boundary_Casimir (by omega)]
  have P:(2:ℝ)≤p:=by exact_mod_cast pp
  have P2:4≤(p:ℝ)^2:=by nlinarith
  have P4:16≤(p:ℝ)^4:=by nlinarith
  apply div_neg_of_neg_of_pos
  · linarith
  · positivity
theorem gravity_color_energy {L G:ℝ}(lp:0<L)(gp:0<G){p:ℕ}(pp:3≤p)(N:ℕ)
    (fluxNorm:π*L^3/(8*G)=(N:ℝ)^2/4):
    Eguchi.energyAtInfinity L (Eguchi.physicalCap L p) G p=
      -(N:ℝ)^2*((p:ℝ)^4-8*p^2+4)/(64*L*p):=by
  have P:(3:ℝ)≤p:=by exact_mod_cast pp
  have A:0<(p:ℝ)^2/4-1:=by nlinarith
  have E:(Eguchi.physicalCap L p)^4=L^4*((p:ℝ)^2/4-1)^2:=by
    unfold Eguchi.physicalCap
    rw [mul_pow,show (sqrt ((p:ℝ)^2/4-1))^4=((sqrt ((p:ℝ)^2/4-1))^2)^2 by ring,sq_sqrt A.le]
  unfold Eguchi.energyAtInfinity
  rw [E]
  calc
    _=π*L^3/(8*G)*(3-4*((p:ℝ)^2/4-1)^2)/(4*L*p):=by
      field_simp [lp.ne',gp.ne',show (p:ℝ)≠0 by positivity];ring
    _=_:=by rw [fluxNorm];field_simp [lp.ne',show (p:ℝ)≠0 by positivity];ring
theorem physical_D3_lens {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)(hG:0<G)(hr:0<r)
    (N:ℕ){p:ℕ}(pp:3≤p)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G):
    Eguchi.energyAtInfinity L (Eguchi.physicalCap L p) G p=
      -(N:ℝ)^2*((p:ℝ)^4-8*p^2+4)/(64*L*p):=
  gravity_color_energy hl hG pp N (Moduli.D3_five_newton_factor hg ha hl ht hG hr N flux iib red)
#print axioms scalar_relative_negative
#print axioms physical_D3_lens
end AdS5CFT4.Gauge.LensScalar
