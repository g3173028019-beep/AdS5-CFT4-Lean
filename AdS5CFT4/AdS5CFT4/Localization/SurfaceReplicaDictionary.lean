import AdS5CFT4.Localization.SurfaceReplicaProbe
import AdS5CFT4.Localization.SurfaceModularLog
/-! # Genuine H¹ cutoff and the independent zero-residue classical d₂
At the zero-time slice the conformal ball map along the defect is
u=x/R=tanh(χ/2)=(exp χ−1)/(exp χ+1). For cutoff e=ε/R the interval
|u|≤1−e has endpoints ±X(e), with X(e)=log((2−e)/e).
The separately computed D3 replica entropy thus has coefficient
4N/3 of log(R/ε), while its independently computed sphere Euler
coefficient is 6N. Only at this classical probe order and with
the independent conformal Ward prescription of SurfaceModularLog
does this fix d₂_cl-probe=6N. This constant is not the continuous
classical scalar-residue contribution and is not an all-coupling result. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceReplicaDictionary
open SurfaceReplicaProbe SurfaceSphereAnomaly SurfaceModularLog
def u(χ:ℝ):ℝ:=(exp χ-1)/(exp χ+1)
def extent(e:ℝ):ℝ:=log ((2-e)/e)
theorem endpoint {e:ℝ}(P:0 < e)(H:e < 1):u (extent e)=1-e:=by
  have Q:0 < 2-e:=by linarith
  unfold u extent
  rw [exp_log (div_pos Q P)]
  field_simp [P.ne'] <;>ring
theorem negative_endpoint {e:ℝ}(P:0 < e)(H:e < 1):u (-extent e)= -(1-e):=by
  have Q:0 < 2-e:=by linarith
  unfold u extent
  rw [exp_neg,exp_log (div_pos Q P)]
  field_simp [P.ne',Q.ne'] <;>ring
theorem actual_length {e:ℝ}(P:0 < e)(H:e < 1):
    extent e-(-extent e)=2*log (1/e)+2*log (2-e):=by
  unfold extent
  rw [log_div (by linarith : 2-e≠0) P.ne',log_div one_ne_zero P.ne',log_one]
  ring
theorem surface_entropy(N:ℕ)(X:ℝ):
    entropy ((N:ℝ)/(2*π^2)) X=4*(N:ℝ)*X/3:=by
  rw [entropy_exact]
  field_simp [pi_ne_zero] <;>ring
theorem finite_part(N:ℕ):
    Tendsto (fun e:ℝ ↦entropy ((N:ℝ)/(2*π^2)) (extent e)-
        (4*(N:ℝ)/3)*log (1/e)) (𝓝[>] 0) (𝓝 (4*(N:ℝ)*log 2/3)):=by
  have A:ContinuousAt (fun e:ℝ ↦(4*(N:ℝ)/3)*log (2-e)) 0:=by fun_prop (disch:=norm_num)
  have K:=A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  norm_num at K
  have X:4*(N:ℝ)/3*log 2=4*(N:ℝ)*log 2/3:=by ring
  rw [X] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e P H
  have P':0 < e:=P
  have H':e < 1:=H
  rw [surface_entropy,extent,log_div (by linarith : 2-e≠0) P'.ne',log_div one_ne_zero P'.ne',log_one]
  ring
theorem independent_probe {N:ℕ}{L T3:ℝ}(F:T3*L^4=(N:ℝ)/(2*π^2)):
    entropy_log (bProbe (2*π*L*T3) L) (bProbe (2*π*L*T3) L)=4*(N:ℝ)/3:=by
  rw [D3b N F];unfold entropy_log;ring
theorem unique_d₂ {N:ℕ}{L T3 d:ℝ}(F:T3*L^4=(N:ℝ)/(2*π^2))
    (E:entropy_log (bProbe (2*π*L*T3) L) d=4*(N:ℝ)/3):
    d=6*(N:ℝ):=by
  rw [D3b N F] at E
  unfold entropy_log at E
  linarith
#print axioms endpoint
#print axioms negative_endpoint
#print axioms finite_part
#print axioms unique_d₂
end AdS5CFT4.Localization.SurfaceReplicaDictionary
