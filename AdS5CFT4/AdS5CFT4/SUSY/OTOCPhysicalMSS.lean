import AdS5CFT4.SUSY.OTOCStripCap
import AdS5CFT4.SUSY.OTOCStripSchwarz
/-! Selected finite-regulator MSS strip result. Explicit physical
condition: uniform endpoint time-ordered Hilbert–Schmidt cap B>0
along both entire real-time edges. A large-N factorization estimate
establishing such a cap, or the existence of a growing chaos regime,
is not asserted. -/
noncomputable section
open Complex
namespace AdS5CFT4.SUSY.OTOC
variable {J:Type*} [Fintype J] [DecidableEq J] [Nonempty J]

theorem actual_OTOC_Schwarz(d:TraceData J){B:ℝ}(hB:0<B)
    (hp:∀t:ℝ,plusCap d t≤B)(hm:∀t:ℝ,minusCap d t≤B)(t:ℝ)
    (ht:‖normalized d B t‖<1):
    ‖deriv (normalized d B) t‖≤Real.pi/d.β*(1-‖normalized d B t‖^2):=
  actual_strip_derivative d.βpos (normalized d B) (normalized_analytic d B)
    (actual_normalized_strip d hB hp hm) t ht

theorem actual_OTOC_MSS_rate(d:TraceData J){B:ℝ}(hB:0<B)
    (hp:∀t:ℝ,plusCap d t≤B)(hm:∀t:ℝ,minusCap d t≤B)(t u:ℝ)
    (hu:0≤u)(h1:u<1)(hr:normalized d B t=u):
    ‖deriv (normalized d B) t‖/(1-u)≤2*Real.pi/d.β:=
  actual_MSS_rate d.βpos (normalized d B) (normalized_analytic d B)
    (actual_normalized_strip d hB hp hm) t u hu h1 hr

#print axioms actual_OTOC_Schwarz
#print axioms actual_OTOC_MSS_rate
end AdS5CFT4.SUSY.OTOC
