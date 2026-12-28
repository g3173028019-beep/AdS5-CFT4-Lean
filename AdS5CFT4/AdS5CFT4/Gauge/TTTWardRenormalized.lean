import AdS5CFT4.Gauge.TTTWardRadial
import AdS5CFT4.Gauge.TTTWardLie
/-! Literal cutoff-relative Ward and finite local p²/p⁴ subtraction.
Both external tensors retain their actual cutoff K₂ amplitudes
multiplying the local contact. The relative subtraction fixes one
finite Weyl-squared scheme at μ. The actual independent intrinsic
curvature-square cubic is kept separate from this radial identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.ShearSpectral AdS5CFT4.Protected.BoundaryTT
open Real Filter Set
open scoped Topology

def normalizedSubWork(x:ℝ):ℝ:= -vacuumFlux x/U x-1/(2*x^2)
theorem normSub_identity {x:ℝ}(hx:0<x):
    normalizedSubWork x=running x-contactCorrection x/U x:=by
  have hU:U x≠0:=(show 0<U x by simpa [profile] using profile_pos (p:=1) (z:=x) (by norm_num) hx).ne'
  unfold normalizedSubWork running contactCorrection
  field_simp [hx.ne',hU]
  <;>ring

theorem normalized_relative {p μ:ℝ}(hp:0<p)(hμ:0<μ):
    Tendsto (fun ε:ℝ=>normalizedSubWork (p*ε)-normalizedSubWork (μ*ε))
      (𝓝[>] 0) (𝓝 (log (p/μ)/4)):=by
  have A:=contact_UV.div UV_vacuum.1 one_ne_zero
  norm_num at A
  have B:=(A.comp (scale_zero hp)).sub (A.comp (scale_zero hμ))
  norm_num at B
  have H:=(relative_running hp hμ).sub B
  norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
  change 0<ε at hε
  change running (p*ε)-running (μ*ε)-(contactCorrection (p*ε)/U (p*ε)-contactCorrection (μ*ε)/U (μ*ε))=_
  rw [normSub_identity (mul_pos hp hε),normSub_identity (mul_pos hμ hε)]
  ring

def localCT(L G μ p ε:ℝ):ℝ:=κ L G*(p^2/(2*ε^2)+p^4*normalizedSubWork (μ*ε))
def renResponse(L G μ p ε:ℝ):ℝ:=cutoffResponse L G p ε-localCT L G μ p ε

theorem actual_cutoff_subtraction {p μ ε:ℝ}(hp:0<p)(hε:0<ε)(L G:ℝ):
    renResponse L G μ p ε=κ L G*p^4*(normalizedSubWork (p*ε)-normalizedSubWork (μ*ε)):=by
  have H:slope p ε/ε^3=p^4*vacuumFlux (p*ε):=slope_over_z3 hp hε
  unfold renResponse cutoffResponse localCT normalizedSubWork profile
  have E:-κ L G*slope p ε/(ε^3*U (p*ε))=-κ L G*(slope p ε/ε^3)/U (p*ε):=by ring
  rw [E,H]
  field_simp [hp.ne',hε.ne']
  <;>ring
theorem actual_renResponse_limit {p μ:ℝ}(hp:0<p)(hμ:0<μ)(L G:ℝ):
    Tendsto (renResponse L G μ p) (𝓝[>] 0) (𝓝 (cTT L G*p^4*log (p/μ))) :=by
  have J:=(normalized_relative hp hμ).const_mul (κ L G*p^4)
  have E:κ L G*p^4*(log (p/μ)/4)=cTT L G*p^4*log (p/μ):=by unfold cTT;ring
  rw [E] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  exact (actual_cutoff_subtraction (μ:=μ) hp hz L G).symm

def renWard(L G μ p q ε:ℝ):ℝ:=bareWard L G p q ε-
    p*q*profile p ε*profile q ε*(localCT L G μ p ε-localCT L G μ q ε)

theorem true_relative_cutoff_Ward {p q ε:ℝ}(hp:0<p)(hq:0<q)(hε:0<ε)(L G μ:ℝ):
    renWard L G μ p q ε=p*q*profile p ε*profile q ε*
      (renResponse L G μ p ε-renResponse L G μ q ε):=by
  unfold renWard renResponse
  rw [actual_cutoff_Ward hp hq hε]
  ring
theorem actual_TTT_longitudinal_limit {p q μ:ℝ}(hp:0<p)(hq:0<q)(hμ:0<μ)(L G:ℝ):
    Tendsto (renWard L G μ p q) (𝓝[>] 0)
      (𝓝 (cTT L G*p*q*(p^4*log (p/μ)-q^4*log (q/μ)))) :=by
  have P:=UV_vacuum.1.comp (scale_zero hp)
  have Q:=UV_vacuum.1.comp (scale_zero hq)
  have H:=((P.mul Q).const_mul (p*q)).mul ((actual_renResponse_limit hp hμ L G).sub
    (actual_renResponse_limit hq hμ L G))
  have E:p*q*(1*1)*(cTT L G*p^4*log (p/μ)-cTT L G*q^4*log (q/μ))=
      cTT L G*p*q*(p^4*log (p/μ)-q^4*log (q/μ)):=by ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
  change p*q*(U (p*ε)*U (q*ε))*(renResponse L G μ p ε-renResponse L G μ q ε)=_
  rw [true_relative_cutoff_Ward hp hq hε]
  unfold profile
  ring
#print axioms actual_cutoff_subtraction
#print axioms actual_renResponse_limit
#print axioms actual_TTT_longitudinal_limit
end AdS5CFT4.Gauge.TTTWard
