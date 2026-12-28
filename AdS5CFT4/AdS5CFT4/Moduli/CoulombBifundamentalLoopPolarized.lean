import AdS5CFT4.Moduli.CoulombBifundamentalLoopPhysical
/-! Actual mixed 2+2 polarization in a single spatial magnetic
component, allowing distinct noncommuting Hermitian generators
inside each light group. The signed difference of four genuine
weak Gaussian functionals extracts the multilinear colour term.
No general four-momentum/non-Abelian amplitude is inferred. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock.LoopColor
open Matrix Complex Real Filter
open scoped Topology

theorem actual_trace_square_difference {N:ℕ}(A C:Mat N):
    ((A+C)^2).trace-((A-C)^2).trace=4*(A*C).trace:=by
  rw [←Matrix.trace_sub,show (A+C)^2-(A-C)^2=(2:ℂ) • (A*C+C*A) by
    rw [two_smul];noncomm_ring]
  rw [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_mul_comm C A]
  simp [smul_eq_mul]
  ring

theorem real_trace_square_difference {N:ℕ}(A C:Mat N):
    ((A+C)^2).trace.re-((A-C)^2).trace.re=4*(A*C).trace.re:=by
  have E:=congrArg Complex.re (actual_trace_square_difference A C)
  simpa [Complex.sub_re,Complex.mul_re] using E

def mixedLoop {N M:ℕ}{A:Mat N}{B:Mat M}(ha:A.IsHermitian)(hb:B.IsHermitian)(mass t:ℝ):ℝ:=
    physicalLoop ha hb mass t-
      physicalLoop ha (Matrix.isHermitian_zero : (0:Mat M).IsHermitian) mass t-
      physicalLoop (Matrix.isHermitian_zero : (0:Mat N).IsHermitian) hb mass t

def readMixed {N M:ℕ}(A:Mat N)(B:Mat M)(mass:ℝ):ℝ:=
    6*(A^2).trace.re*(B^2).trace.re/(16*π^2*mass^4)

theorem actual_polarized_read {N M:ℕ}(A C:Mat N)(B D:Mat M)(mass:ℝ):
    (readMixed (A+C) (B+D) mass-readMixed (A-C) (B+D) mass-
      readMixed (A+C) (B-D) mass+readMixed (A-C) (B-D) mass)/4=
      24*(A*C).trace.re*(B*D).trace.re/(16*π^2*mass^4):=by
  unfold readMixed
  calc
    _=6*(((A+C)^2).trace.re-((A-C)^2).trace.re)*
        (((B+D)^2).trace.re-((B-D)^2).trace.re)/(4*(16*π^2*mass^4)):=by ring
    _=_:=by rw [real_trace_square_difference,real_trace_square_difference];ring

def polarizedLoop {N M:ℕ}{A C:Mat N}{B D:Mat M}
    (ha:A.IsHermitian)(hc:C.IsHermitian)(hb:B.IsHermitian)(hd:D.IsHermitian)(mass t:ℝ):ℝ:=
    (mixedLoop (ha.add hc) (hb.add hd) mass t-mixedLoop (ha.sub hc) (hb.add hd) mass t-
      mixedLoop (ha.add hc) (hb.sub hd) mass t+mixedLoop (ha.sub hc) (hb.sub hd) mass t)/4

theorem actual_polarized_weak {N M:ℕ}{A C:Mat N}{B D:Mat M}
    (ha:A.IsHermitian)(hc:C.IsHermitian)(hb:B.IsHermitian)(hd:D.IsHermitian)
    (a:A.trace=0)(c:C.trace=0)(b:B.trace=0)(d:D.trace=0){mass:ℝ}(mp:0<mass):
    Tendsto (fun t=>polarizedLoop ha hc hb hd mass t/t^4) (𝓝[≠] 0)
      (𝓝 (24*(A*C).trace.re*(B*D).trace.re/(16*π^2*mass^4))):=by
  have A1:Tendsto (fun t=>mixedLoop (ha.add hc) (hb.add hd) mass t/t^4) (𝓝[≠] 0)
      (𝓝 (readMixed (A+C) (B+D) mass)):=
    mixed_weak_quartic _ _ (by rw [trace_add,a,c,zero_add]) (by rw [trace_add,b,d,zero_add]) mp
  have A2:Tendsto (fun t=>mixedLoop (ha.sub hc) (hb.add hd) mass t/t^4) (𝓝[≠] 0)
      (𝓝 (readMixed (A-C) (B+D) mass)):=
    mixed_weak_quartic _ _ (by rw [trace_sub,a,c,sub_self]) (by rw [trace_add,b,d,zero_add]) mp
  have A3:Tendsto (fun t=>mixedLoop (ha.add hc) (hb.sub hd) mass t/t^4) (𝓝[≠] 0)
      (𝓝 (readMixed (A+C) (B-D) mass)):=
    mixed_weak_quartic _ _ (by rw [trace_add,a,c,zero_add]) (by rw [trace_sub,b,d,sub_self]) mp
  have A4:Tendsto (fun t=>mixedLoop (ha.sub hc) (hb.sub hd) mass t/t^4) (𝓝[≠] 0)
      (𝓝 (readMixed (A-C) (B-D) mass)):=
    mixed_weak_quartic _ _ (by rw [trace_sub,a,c,sub_self]) (by rw [trace_sub,b,d,sub_self]) mp
  have L:=(((A1.sub A2).sub A3).add A4).div_const 4
  rw [actual_polarized_read] at L
  apply L.congr'
  filter_upwards [] with t
  unfold polarizedLoop
  ring

#print axioms actual_trace_square_difference
#print axioms actual_polarized_read
#print axioms actual_polarized_weak
end AdS5CFT4.Moduli.CoulombBlock.LoopColor
