import AdS5CFT4.SUSY.NSBoundaryFields
import AdS5CFT4.SUSY.NSBoundaryGaugino
/-! Finite colour actual gauge-theory insertion. The literal
δΨ from the original polynomial colour curvature is evaluated
at the boundary; its projection follows without any replacement
by an effective scalar field. Normal fermion flux uses the
original trace pairing of two independently varied coefficients. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.IIBSpin.NSBoundary
open ClassicalSYM AdS5CFT4.Gauge
def physicalCurvature {N:ℕ}(B:VecField N)(i j:I10):Colour N P4:=
 tensor pc B (labelEquiv i) (labelEquiv j)
lemma eval_cmul_entry {N:ℕ}(x:Space→ℂ)(c:ℂ)(A:Colour N P4)(a b:Fin N):
 MvPolynomial.eval x ((c • A) a b)=c • MvPolynomial.eval x (A a b):=by
 simpa only [Matrix.smul_apply,smul_eq_mul] using MvPolynomial.smul_eval x (A a b) c
theorem eval_gaugino_entry {N:ℕ}(x:Space→ℂ)(B:VecField N)(ε:V32)(a b:Fin N):
 (fun s=>MvPolynomial.eval x (deltaGaugino (X:=Colour N P4) ε (physicalCurvature B) s a b))=
 deltaGaugino (X:=ℂ) ε (fun i j=>boundaryEval x (physicalCurvature B i j) a b):=by
 funext s
 unfold deltaGaugino
 simp only [Matrix.sum_apply,map_sum,eval_cmul_entry,boundaryEval,Matrix.map_apply]
theorem actual_finite_color_delta {N:ℕ}(x:Space→ℂ)(hx:x 3=0)(B:VecField N)
 (h:reflectedFields B)(ε:V32)(e:gateFix ε)(a b:Fin N):
 gateFix (fun s=>MvPolynomial.eval x (deltaGaugino (X:=Colour N P4) ε (physicalCurvature B) s a b)):=by
 rw [eval_gaugino_entry]
 apply actual_gaugino_projection ε e
 intro i j hj
 have E:labelSign (labelEquiv i)*labelSign (labelEquiv j)≠1:=by simpa [labelSign] using hj
 exact congrArg (fun A:Colour N ℂ=>A a b) (actual_mixed_curvature x hx B h (labelEquiv i) (labelEquiv j) E)
def colorSpinor {N:ℕ}(ψ:S32→Colour N ℂ)(a b:Fin N):V32:=fun s=>ψ s a b
def fermionFlux {N:ℕ}(ψ χ:S32→Colour N ℂ):ℂ:=
 ∑a:Fin N,∑b:Fin N,bil (colorSpinor ψ a b) (colorSpinor χ b a) (chargeC*g10 (Janus.ji 0))
theorem actual_color_flux {N:ℕ}(ψ χ:S32→Colour N ℂ)
 (h:∀a b,gateFix (colorSpinor ψ a b))(j:∀a b,gateFix (colorSpinor χ a b)):
 fermionFlux ψ χ=0:=by
 unfold fermionFlux
 apply Finset.sum_eq_zero
 intro a _
 apply Finset.sum_eq_zero
 intro b _
 exact physical_normal_spin_flux _ _ (h a b) (j b a)
private theorem swap_four_sums {A B C D:Type*}[Fintype A][Fintype B][Fintype C][Fintype D]
 (F:A→B→C→D→ℂ):
 (∑a:A,∑b:B,∑c:C,∑d:D,F a b c d)=(∑c:C,∑d:D,∑a:A,∑b:B,F a b c d):=by
 calc
  _=∑a:A,∑c:C,∑b:B,∑d:D,F a b c d:=by
    apply Finset.sum_congr rfl;intro a _;rw [Finset.sum_comm]
  _=∑c:C,∑a:A,∑b:B,∑d:D,F a b c d:=by rw [Finset.sum_comm]
  _=∑c:C,∑a:A,∑d:D,∑b:B,F a b c d:=by
    apply Finset.sum_congr rfl;intro c _
    apply Finset.sum_congr rfl;intro a _;rw [Finset.sum_comm]
  _=_:=by apply Finset.sum_congr rfl;intro c _;rw [Finset.sum_comm]
theorem actual_trace_flux {N:ℕ}(ψ χ:S32→Colour N ℂ):
 fermionFlux ψ χ=∑s:S32,∑t:S32,(chargeC*g10 (Janus.ji 0)) s t*pair (ψ s) (χ t):=by
 unfold fermionFlux bil colorSpinor pair Matrix.trace Matrix.diag
 let A:=chargeC*g10 (Janus.ji 0)
 change (∑a:Fin N,∑b:Fin N,(fun s=>ψ s a b) ⬝ᵥ (A *ᵥ (fun t=>χ t b a)))=
  ∑s:S32,∑t:S32,A s t*(∑a:Fin N,(ψ s*χ t) a a)
 simp only [dotProduct,Matrix.mulVec,Matrix.mul_apply,Finset.mul_sum]
 rw [swap_four_sums]
 apply Finset.sum_congr rfl
 intro s _
 apply Finset.sum_congr rfl
 intro t _
 apply Finset.sum_congr rfl
 intro a _
 apply Finset.sum_congr rfl
 intro b _
 ring
theorem actual_color_supercurrent {N:ℕ}(x:Space→ℂ)(hx:x 3=0)(C0:VecField N)(h:reflectedFields C0)
 (ε:V32)(e:gateFix ε)(ψ:S32→Colour N ℂ)(j:∀a b,gateFix (colorSpinor ψ a b)):
 (∑a:Fin N,∑b:Fin N,∑i:I10,∑k:I10,
  boundaryEval x (physicalCurvature C0 i k) a b*
   bil ε (colorSpinor ψ b a) (chargeC*g10 i*g10 k*g10 (Janus.ji 0)))=0:=by
 apply Finset.sum_eq_zero;intro a _
 apply Finset.sum_eq_zero;intro b _
 apply actual_supercurrent_boundary ε _ e (j b a)
 intro i k hk
 have E:labelSign (labelEquiv i)*labelSign (labelEquiv k)≠1:=by simpa [labelSign] using hk
 exact congrArg (fun A:Colour N ℂ=>A a b) (actual_mixed_curvature x hx C0 h (labelEquiv i) (labelEquiv k) E)
#print axioms actual_color_supercurrent
#print axioms eval_gaugino_entry
#print axioms actual_finite_color_delta
#print axioms actual_trace_flux
#print axioms actual_color_flux
end AdS5CFT4.SUSY.IIBSpin.NSBoundary
