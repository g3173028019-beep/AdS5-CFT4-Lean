import AdS5CFT4.Protected.TauGaussianQuad
import AdS5CFT4.Protected.TauSpinGram
import AdS5CFT4.Protected.GauginoSUFree
/-! Actual colour-and-spin normal ordered marginal quadratic seeds
in the free SU(N) adjoint frame. The trace convention is tr(TaTb)=
δab/2, and increasing slots compensate the 1/2 in the trace. This
is the connected separated Wick term; local self-contractions are
removed by the genuine Hermite Wick transform at each insertion. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open Finset Complex MvPolynomial
open WickReal Frame AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Gauge AdS5CFT4.Gauge.FreeVector AdS5CFT4.Gauge.Anomaly
open scoped BigOperators Classical ComplexConjugate
abbrev FLabel(d:ℕ):=Fin d×Fslot
def leftRows(d:ℕ)(c:Fin d)(i:Fslot):FLabel d→ℂ:=unitRow (c,i)
def rightRows(d:ℕ)(M:Fslot→Fslot→ℝ)(c:Fin d)(i:Fslot)(a:FLabel d):ℂ:=
 if a.1=c then (M a.2 i:ℂ) else 0
lemma row_pair(d:ℕ)(M:Fslot→Fslot→ℝ)(c e:Fin d)(i j:Fslot):
 pairing (leftRows d c i) (rightRows d M e j)=if c=e then (M i j:ℂ) else 0:=by
 unfold leftRows;rw [unit_pair];rfl
def density(d:ℕ)(o:Bool)(A:Fin d→Fslot→FLabel d→ℂ):P (FLabel d):=
 ∑c:Fin d,∑i:Fslot,C (spinWeight o i:ℂ)*(creation (A c i)*creation (A c (spinMap o i)))
/-- This is the literal quadratic density before normal ordering. -/
theorem density_eval(d:ℕ)(o:Bool)(A:Fin d→Fslot→FLabel d→ℂ)(X:FLabel d→ℂ):
 eval X (density d o A)=∑c:Fin d,∑i:Fslot,(spinWeight o i:ℂ)*
   (∑j:FLabel d,A c i j*X j)*(∑j:FLabel d,A c (spinMap o i) j*X j):=by
 simp only [density,map_sum,map_mul,eval_C,creation,eval_X]
 apply sum_congr rfl;intro c hc
 apply sum_congr rfl;intro i hi;ring
def measuredDensity(d:ℕ)(M:Fslot→Fslot→ℝ)(o p:Bool):ℂ:=
 WickReal.gram (density d o (leftRows d)) (density d p (rightRows d M))
theorem measured_colour_spin(d:ℕ)(M:Fslot→Fslot→ℝ)(o p:Bool):
 measuredDensity d M o p=(d:ℂ)*(spinGram M o p:ℝ):=by
 rw [measuredDensity,all_polynomials]
 unfold density
 simp_rw [inner_sum_left,inner_sum_right,inner_scalarL,inner_scalarR,quadratic_measured,row_pair,Complex.conj_ofReal]
 have E(c e:Fin d)(i j:Fslot):
   (spinWeight o i:ℂ)*((spinWeight p j:ℂ)*
    ((if c=e then (M i j:ℂ) else 0)*(if c=e then (M (spinMap o i) (spinMap p j):ℂ) else 0)+
      (if c=e then (M i (spinMap p j):ℂ) else 0)*(if c=e then (M (spinMap o i) j:ℂ) else 0)))=
   if c=e then ((spinWeight o i*spinWeight p j*
     (M i j*M (spinMap o i) (spinMap p j)+M i (spinMap p j)*M (spinMap o i) j):ℝ):ℂ) else 0:=by
   by_cases H:c=e <;>simp [H] <;>ring
 simp_rw [E]
 have H(c:Fin d)(i:Fslot):
   (∑e:Fin d,∑j:Fslot,if c=e then ((spinWeight o i*spinWeight p j*
     (M i j*M (spinMap o i) (spinMap p j)+M i (spinMap p j)*M (spinMap o i) j):ℝ):ℂ) else 0)=
    ∑j:Fslot,((spinWeight o i*spinWeight p j*
     (M i j*M (spinMap o i) (spinMap p j)+M i (spinMap p j)*M (spinMap o i) j):ℝ):ℂ):=by
   rw [sum_eq_single c]
   · simp
   · intro e he hn;simp [Ne.symm hn]
   · simp
 simp_rw [H]
 unfold spinGram
 push_cast
 simp [Finset.sum_const,nsmul_eq_mul]
theorem actual_SU_seed(N:ℕ)(hN:0<N)(y:ℝ)(r:Point)(hr:rSquare r≠0):
 measuredDensity (adjointDim N) (physicalF y r) false false=12*((N:ℂ)^2-1)*(Fscale y r:ℂ)^2 ∧
 measuredDensity (adjointDim N) (physicalF y r) true true= -12*((N:ℂ)^2-1)*(Fscale y r:ℂ)^2 ∧
 measuredDensity (adjointDim N) (physicalF y r) true false=0 ∧
 measuredDensity (adjointDim N) (physicalF y r) false true=0:=by
 obtain ⟨A,B,C,D⟩:=physical_spin y r hr
 simp_rw [measured_colour_spin,AdS5CFT4.Protected.Gaugino.adjoint_color_cast N hN,A,B,C,D]
 push_cast
 exact ⟨by ring,by ring,by ring,by ring⟩
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.density_eval
#print axioms AdS5CFT4.Protected.Tau.measured_colour_spin
#print axioms AdS5CFT4.Protected.Tau.actual_SU_seed
