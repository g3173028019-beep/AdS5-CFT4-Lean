import AdS5CFT4.Moduli.LLMRegularWrappedD3
import AdS5CFT4.Moduli.LLMRegularColorProbe
noncomputable section
namespace AdS5CFT4.Moduli.LLM.RegularProbe
open Real Filter Set MeasureTheory
open scoped Topology
/-- Actual positive-radius cap and Berry response on each regular colored open patch.
Physical orientation and tension are the original selected wrapped-D3 inputs. -/
theorem measured_cap_Berry {S:Set ℂ}(hS:MeasurableSet S){δ:ℝ}(d:0<δ)(sep:∀p∈S,δ≤‖p‖)(sp:0<volume S)
 {gs alpha e:ℝ}(g:0<gs)(a:0<alpha)(he:e=1∨e= -1):
 Tendsto (radiusSq e (A S)) (𝓝[>]0) (𝓝 (sqrt (1/A S 0))) ∧
 Tendsto (fun y=> -4*tension gs alpha*hatCurl e (A S) y) (𝓝[>]0) (𝓝 (e/cellHbar gs alpha)):=by
 obtain ⟨p,C,J,L⟩:=measured_regular_data hS d sep sp
 exact ⟨actual_cap he (A S) C p,actual_Berry g a e (A S) (D S) J L⟩
theorem actual_cell_flux {gs alpha:ℝ}(g:0<gs)(a:0<alpha)(e:ℝ):
 (e/cellHbar gs alpha)*(2*π*cellHbar gs alpha)=2*π*e:=by
 unfold cellHbar
 field_simp [pi_ne_zero,g.ne',a.ne'] <;>ring
#print axioms measured_cap_Berry
#print axioms actual_cell_flux
end AdS5CFT4.Moduli.LLM.RegularProbe
