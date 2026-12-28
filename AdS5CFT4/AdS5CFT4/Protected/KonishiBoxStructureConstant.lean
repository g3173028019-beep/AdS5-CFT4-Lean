import AdS5CFT4.Protected.KonishiBoxShortDistance
import AdS5CFT4.Protected.KonishiMixedOPELog
/-! Selected one-loop unit-normalized O₂ O₂ Konishi structure
constant in the simultaneous short-distance singlet channel.
Physical input: Eden, Heslop, Korchemsky, Sokatchev,
arXiv:1108.3557, eqs. (2.22),(4.12)-(4.13),(4.19),(4.29),
with a=gYM² N/(4π²), their signed box = −Φ/4,
and the leading singlet after the protected subtraction normalized
by the tree Konishi square. This gives the one-loop reduced response
−(3/2) C₀² a Φ. The actual finite part of Φ is measured here.
The leading-OPE matching condition is explicitly stated and
does not presume the finite coupling coefficient that is derived. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiBox
open Real Filter AdS5CFT4.Protected.KonishiVertex
open scoped Topology

def c0(N:ℕ):ℝ:=finiteKonishiCurve N 2
def aSlope(N:ℕ):ℝ:=(N:ℝ)/(4*π^2)
def graphScale(N:ℕ):ℝ:= -(3/2)*c0 N^2*aSlope N
def sourceOneLoop(N:ℕ)(u:ℝ):ℝ:=graphScale N*sectionBox u
def independentLog(N:ℕ):ℝ:=c0 N^2*gammaSlope N/2

lemma physical_source_matches_log(N:ℕ): -graphScale N=independentLog N:=by
 unfold graphScale independentLog aSlope
 rw [gammaSlope_read]
 ring

/-- Independent actual source Feynman parameter integral leaves
a definite finite constant after subtracting the measured OPE log. -/
theorem actual_source_constant(N:ℕ):
 Tendsto (fun u:ℝ=>sourceOneLoop N u-independentLog N*log u)
 (𝓝[>] 0) (𝓝 (-(c0 N^2*gammaSlope N))) :=by
 have E:=short_distance_constant.const_mul (graphScale N)
 have H:=physical_source_matches_log N
 have A:graphScale N*2= -(c0 N^2*gammaSlope N):=by
   unfold independentLog at H;linarith only [H]
 rw [A] at E
 convert E using 1
 funext u
 unfold sourceOneLoop
 rw [←H]
 ring

/-- Unit-primary normalized OPE square after the leading U is
removed. At fixed positive u the ordinary weak-coupling derivative
includes both the constant and the real exponent logarithm. -/
def normalizedPrimary(N:ℕ)(C:ℝ→ℝ)(u g:ℝ):ℝ:=
 (C g)^2*exp (g*gammaSlope N*log u/2)

theorem actual_primary_first(N:ℕ)(C:ℝ→ℝ)(u c1:ℝ)
 (hC:HasDerivAt C c1 0)(h0:C 0=c0 N):
 HasDerivAt (normalizedPrimary N C u)
  (2*c0 N*c1+independentLog N*log u) 0:=by
 have E:=((((hasDerivAt_id' (0:ℝ)).const_mul (gammaSlope N)).mul_const (log u)).div_const 2).exp
 have H:HasDerivAt (fun g:ℝ=>exp (g*gammaSlope N*log u/2)) (gammaSlope N*log u/2) 0:=by
   convert E using 1
   · funext g;simp [mul_comm]
   · simp
 have A:=(hC.pow 2).mul H
 convert A using 1
 · rfl
 · simp [h0,independentLog]
   ring

lemma c0_pos {N:ℕ}(hN:2≤N):0<c0 N:=by
 have hn:(2:ℝ)≤N:=by exact_mod_cast hN
 unfold c0 finiteKonishiCurve
 exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by nlinarith))

/-- The physical matching hypothesis says the remaining normalized
selected one-loop OPE contributions are o(1) in the simultaneous
short-distance limit; the C₀C₁ constant is not an input. Uniqueness
of the actual measured finite limit then fixes C₁. -/
theorem selected_structure_constant {N:ℕ}(hN:2≤N)(c1:ℝ)
 (hOPE:Tendsto (fun u:ℝ=>sourceOneLoop N u-(2*c0 N*c1+independentLog N*log u))
       (𝓝[>] 0) (𝓝 0)):
 c1= -(gammaSlope N/2)*c0 N:=by
 have H:=hOPE.const_add (2*c0 N*c1)
 simp only [add_zero] at H
 have E:Tendsto (fun u:ℝ=>sourceOneLoop N u-independentLog N*log u)
      (𝓝[>] 0) (𝓝 (2*c0 N*c1)):=H.congr (fun u=>by ring)
 have Q:=tendsto_nhds_unique E (actual_source_constant N)
 apply mul_left_cancel₀ (c0_pos hN).ne'
 linear_combination Q/2

theorem relative_first_correction {N:ℕ}(hN:2≤N)(c1:ℝ)
 (hOPE:Tendsto (fun u:ℝ=>sourceOneLoop N u-(2*c0 N*c1+independentLog N*log u))
       (𝓝[>] 0) (𝓝 0)):
 c1/(c0 N)= -3*(N:ℝ)/(8*π^2):=by
 rw [selected_structure_constant hN c1 hOPE,mul_div_cancel_right₀ _ (c0_pos hN).ne',gammaSlope_read]
 ring

#print axioms physical_source_matches_log
#print axioms actual_source_constant
#print axioms actual_primary_first
#print axioms selected_structure_constant
#print axioms relative_first_correction
end AdS5CFT4.Protected.KonishiBox
