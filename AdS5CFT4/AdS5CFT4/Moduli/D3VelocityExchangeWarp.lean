import AdS5CFT4.Moduli.D3VelocityExchange
noncomputable section
namespace AdS5CFT4.Moduli.VelocityExchange
open Real
theorem actual_probe_exchange {gs α r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)(v:ℝ)(hv:v^2<1):
 HasDerivAt (fun e:ℝ=>Probe4.velLag (Probe4.tension3 gs α) (1+e*(d3Charge gs α 1/r^4)) v) (interactionL gs α r v) 0:=by
 have A:HasDerivAt (fun e:ℝ=>1+e*(d3Charge gs α 1/r^4)) (d3Charge gs α 1/r^4) 0:=by
   simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (d3Charge gs α 1/r^4)).const_add 1
 rw [absolute_match gp ap rp]
 have B:HasDerivAt (fun H=>Probe4.velLag (Probe4.tension3 gs α) H v) (Probe4.tension3 gs α*exchange v/2) (1+0*(d3Charge gs α 1/r^4)):=by simpa using actual_probe_warp_jet (Probe4.tension3 gs α) v hv
 exact B.comp 0 A
#print axioms actual_probe_exchange
end AdS5CFT4.Moduli.VelocityExchange
