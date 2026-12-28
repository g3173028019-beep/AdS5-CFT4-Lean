import AdS5CFT4.Protected.SingleParticleExtremal
import AdS5CFT4.Protected.ExtremalGreenRead
import AdS5CFT4.Protected.ExtremalThreeSchemes

/-! The finite extremal counterterm which would implement the
actual single-particle zero, rather than the raw single-trace
operator's nonzero regulated answer. The bulk regulated integral
and the entire boundary Wronskian are independently measured and
the relative coefficient is unique in THIS boundary ansatz.
Identification of that ansatz with the full nonlinear IIB
variational boundary action remains physical input. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.ExtremalBoundary
open Real MeasureTheory Filter Set
open AdS5CFT4.Protected.Extreme
open AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.Witten.Contact
open scoped Topology

def subtractCoeff(q r:ℝ):ℝ:=-slope 0 q r/(4*(q+r-2))

/-- For the chosen analytic LMRS interpolation, the actual
regularized bulk residue plus the full finite-height
boundary readout vanish precisely at this relative coefficient.
No bare extremal contact integral is illegally evaluated. -/
theorem zero_counterterm_iff{q r:ℝ}(hq:2≤q)(hr:2≤r)
 {x y w:E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w)(C:ℝ):
 Tendsto (fun t=>scheme 0 t q r*(∫Z,density t q r x y w Z ∂halfSpace 4)+
    C*boundaryRead q r x y w (fun _=>1) t) (𝓝[>] 0) (𝓝 0)↔
 C=subtractCoeff q r:=by
 have H:=scheme_residue 0 hq hr hxy hyw hxw (fun _=>1) measurable_const continuousAt_const
   (B:=1) (fun _=>by norm_num)
 simp only [add_zero,mul_one,one_mul] at H
 have B: Tendsto (boundaryRead q r x y w (fun _=>1)) (𝓝[>] 0)
  (𝓝 (4*(q+r-2)*residue q r x y w)):=by
  simpa using full_boundary hq hr hxy hyw hxw (fun _=>1) measurable_const continuousAt_const
   (B:=1) (fun _=>by norm_num)
 have E:=H.add (B.const_mul C)
 rw [←mul_assoc,←add_mul] at E
 have P:=residue_pos hq hr hyw hxw
 have nz:4*(q+r-2)≠0:=by linarith
 constructor
 · intro h
   have K:=tendsto_nhds_unique E h
   have J:slope 0 q r+C*(4*(q+r-2))=0:=(mul_eq_zero.mp K).resolve_right P.ne'
   unfold subtractCoeff;apply (eq_div_iff nz).mpr;linarith
 · intro h
   have J:C*(4*(q+r-2))= -slope 0 q r:=(eq_div_iff nz).mp h
   rw [J,add_neg_cancel,zero_mul] at E
   exact E

/-- The exact finite-rank holomorphic extremal pairing and the
independent specified bulk subtraction both vanish. This selected
comparison makes the distinction between the raw trace and the
canonical protected single-particle basis explicit. -/
theorem selected_zero{N q r:ℕ}(hN:q+r≤N)(hq:2≤q)(hr:2≤r)
 {x y w:E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 Gaussian.inner (projectedSingle N (q+r)) (projectedSingle N q*projectedSingle N r)=0 ∧
 Tendsto (fun t=>scheme 0 t q r*(∫Z,density t q r x y w Z ∂halfSpace 4)+
    subtractCoeff q r*boundaryRead q r x y w (fun _=>1) t) (𝓝[>] 0) (𝓝 0):=by
 exact ⟨three_single_extremal hN (by omega) (by omega),
  (zero_counterterm_iff (by exact_mod_cast hq) (by exact_mod_cast hr) hxy hyw hxw _).mpr rfl⟩

#print axioms zero_counterterm_iff
#print axioms selected_zero
end AdS5CFT4.Protected.SingleParticle.ExtremalBoundary
