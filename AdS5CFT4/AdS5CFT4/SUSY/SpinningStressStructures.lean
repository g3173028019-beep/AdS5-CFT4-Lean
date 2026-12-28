import AdS5CFT4.SUSY.SpinningStressTrace
import AdS5CFT4.SUSY.SpinningMarginalAngularRead
/-! The six parity-even stress-leg structures, indexed by how many H12 and
H23 factors consume the two stress polarizations. The external leg
remaining exponents are p and q, with j cross-H13 factors. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open BigOperators Complex MeasureTheory

inductive StressPattern where
| vv | vl | vr | ll | rr | lr

def leftDegree:StressPattern→ℕ
| .vv | .vr | .rr=>0
| .vl | .lr=>1
| .ll=>2

def rightDegree:StressPattern→ℕ
| .vv | .vl | .ll=>0
| .vr | .lr=>1
| .rr=>2

def stressFactor(t:StressPattern)(s:S)(z w u:Four):ℂ:=
  match t with
  | .vv=>v2 s u*v2 s u
  | .vl=>v2 s u*h12 s z u
  | .vr=>v2 s u*h23 s w u
  | .ll=>h12 s z u*h12 s z u
  | .rr=>h23 s w u*h23 s w u
  | .lr=>h12 s z u*h23 s w u

def pairTerm(j p q:ℕ)(z w:Four)(s:S):ℂ:=structureTerm (j+p) (j+q) j z w s

lemma actual_pair_term(j p q:ℕ)(z w:Four)(s:S):
    pairTerm j p q z w s=(dot z w)^j*pol z s.val^p*(-pol w s.val)^q:=by
  unfold pairTerm
  rw [actual_structure,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

def stressTerm(t:StressPattern)(j p q:ℕ)(s:S)(z w u:Four):ℂ:=
  pairTerm j p q z w s*stressFactor t s z w u

def stressRadialTerm(t:StressPattern)(j p q:ℕ)(z w:Four)(s:S):ℂ:=
  radialRead s (fun u=>stressTerm t j p q s z w u)

def leadingWeight:StressPattern→ℂ
| .vv=>3/4
| .vl | .vr=> -3/4
| .ll | .rr=>1
| .lr=>1/2

def traceWeight:StressPattern→ℂ
| .lr=> -1/4
| _=>0

theorem actual_stress_radial(t:StressPattern)(j p q:ℕ)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0)(s:S):
    stressRadialTerm t j p q z w s=
      leadingWeight t*pairTerm j (p+leftDegree t) (q+rightDegree t) z w s+
      traceWeight t*pairTerm (j+1) p q z w s:=by
  unfold stressRadialTerm stressTerm
  rw [trace_read_mul]
  have VV:radialRead s (stressFactor .vv s z w)=3/4:=radial_vv s
  have VL:radialRead s (stressFactor .vl s z w)= -(3/4)*pol z s.val:=radial_vh12 s z
  have VR:radialRead s (stressFactor .vr s z w)=(3/4)*pol w s.val:=radial_vh23 s w
  have LL:radialRead s (stressFactor .ll s z w)=pol z s.val^2:=radial_h12h12 s z hz
  have RR:radialRead s (stressFactor .rr s z w)=pol w s.val^2:=radial_h23h23 s w hw
  have LR:radialRead s (stressFactor .lr s z w)=
    -(1/2)*(pol z s.val*pol w s.val)-(1/4)*dot z w:=radial_h12h23 s z w
  cases t <;> simp only [VV,VL,VR,LL,RR,LR,leadingWeight,
    traceWeight,leftDegree,rightDegree,actual_pair_term,Nat.add_zero,pow_succ] <;> ring

lemma pair_term_cont(j p q:ℕ)(z w:Four):Continuous (pairTerm j p q z w):=
  term_cont (j+p) (j+q) j z w

theorem actual_stress_radial_cont(t:StressPattern)(j p q:ℕ)(z w:Four)
    (hz:dot z z=0)(hw:dot w w=0):Continuous (stressRadialTerm t j p q z w):=by
  rw [show stressRadialTerm t j p q z w=fun s=>
    leadingWeight t*pairTerm j (p+leftDegree t) (q+rightDegree t) z w s+
    traceWeight t*pairTerm (j+1) p q z w s from
      funext (actual_stress_radial t j p q z w hz hw)]
  exact (continuous_const.mul (pair_term_cont _ _ _ z w)).add
    (continuous_const.mul (pair_term_cont _ _ _ z w))

#print axioms actual_stress_radial
#print axioms actual_stress_radial_cont
end AdS5CFT4.SUSY.SpinningMarginal
