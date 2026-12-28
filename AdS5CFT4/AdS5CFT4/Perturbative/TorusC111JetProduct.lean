import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
/-! Elementary second jet multiplication, with uniform product
majorants. Unlike an abstract graph identity, both differential
entries follow from the actual product rule. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real

structure RealJet where
  value : ℝ
  first : ℝ
  second : ℝ

def jetMul(a b:RealJet):RealJet:=
  ⟨a.value*b.value,a.first*b.value+a.value*b.first,
    a.second*b.value+2*a.first*b.first+a.value*b.second⟩

def zeroJet:RealJet:=⟨0,0,0⟩

def hasRealJet(f:ℝ→RealJet)(t:ℝ):Prop:=
  HasDerivAt (fun s=>(f s).value) (f t).first t ∧
  HasDerivAt (fun s=>(f s).first) (f t).second t

theorem jetMul_valid(f g:ℝ→RealJet)(t:ℝ)(F:hasRealJet f t)(G:hasRealJet g t):
    hasRealJet (fun s=>jetMul (f s) (g s)) t:=by
  refine ⟨?_,?_⟩
  · exact F.1.mul G.1
  · have H:=(F.2.mul G.1).add (F.1.mul G.2)
    convert H using 1 <;> first | rfl | (funext s;rfl) | (simp only [jetMul,Pi.mul_apply,Pi.add_apply];ring)

def jetBound(a:RealJet)(A:ℝ):Prop:=
  |a.value|≤A∧|a.first|≤A∧|a.second|≤A

theorem jetMul_bound(a b:RealJet)(A B:ℝ)(hA:0≤A)(hB:0≤B)
    (H:jetBound a A)(K:jetBound b B):jetBound (jetMul a b) (4*A*B):=by
  have P(u v:ℝ)(hu:|u|≤A)(hv:|v|≤B):|u*v|≤A*B:=by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg v) hA
  have AB:0≤A*B:=mul_nonneg hA hB
  refine ⟨?_,?_,?_⟩
  · change |a.value*b.value|≤4*A*B
    exact (P _ _ H.1 K.1).trans (by linarith)
  · change |a.first*b.value+a.value*b.first|≤4*A*B
    calc
      _≤|a.first*b.value|+|a.value*b.first|:=abs_add_le _ _
      _≤A*B+A*B:=add_le_add (P _ _ H.2.1 K.1) (P _ _ H.1 K.2.1)
      _≤_:=by linarith
  · change |a.second*b.value+2*a.first*b.first+a.value*b.second|≤4*A*B
    calc
      _≤|a.second*b.value+2*a.first*b.first|+|a.value*b.second|:=abs_add_le _ _
      _≤|a.second*b.value|+|2*a.first*b.first|+|a.value*b.second|:=
        add_le_add (abs_add_le (a.second*b.value) (2*a.first*b.first)) le_rfl
      _≤A*B+2*(A*B)+A*B:=by
        apply add_le_add _ (P _ _ H.1 K.2.2)
        apply add_le_add (P _ _ H.2.2 K.1)
        rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        exact mul_le_mul_of_nonneg_left (P _ _ H.2.1 K.2.1) (by norm_num)
      _=_:=by ring

#print axioms jetMul_valid
#print axioms jetMul_bound
end AdS5CFT4.Perturbative.Torus
