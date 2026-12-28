import AdS5CFT4.Perturbative.TwistTwoEulerParity
import AdS5CFT4.Perturbative.TwistTwoHarmonicTail
/-! # Independent gauge-side large-even-spin two-loop endpoint
Input: the direct two-loop universal twist-two anomalous dimension,
Kotikov--Lipatov--Velizhanin hep-ph/0301021 Eq.(18), including its stated additional finite coupling
redefinition beyond MS-to-DR and the standard positive anomalous-dimension
convention;
compare hep-th/0412188 Eq.(5.6), rescaling to g=√λ/(4π).
The following kernel computations derive the large-spin constants from
the literal finite harmonic sums, not from a BES asymptotic assumption.
Neither higher orders nor finite-N operator mixing are included. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwo
open Real Filter Finset
open scoped Topology BigOperators

def gammaTwo (n:ℕ):ℝ:=-16*(hsum 3 n+alt 3 n-2*nested n+2*H n*(hsum 2 n+alt 2 n))
def gammaThroughTwo (g:ℝ) (n:ℕ):ℝ:=8*g^2*H n+g^4*gammaTwo n
def scalingThroughTwo(g:ℝ):ℝ:=8*g^2-16*Z 2*g^4

/-- The source's tilde S_{1,2} uses the inverse outer power one and
the signed inner power two, rather than the reversed nested sum. -/
def sourceNested(n:ℕ):ℝ:=∑k∈range n,alt 2 (k+1)/pos k
def Qhat(n:ℕ):ℝ:= -(4/3)*H n+16*H n*hsum 2 n+8*hsum 3 n-8*alt 3 n+16*sourceNested n

theorem finite_stuffle(n:ℕ):
    H n*alt 2 n=nested n+sourceNested n-alt 3 n:=by
  induction n with
  | zero=>simp [H,alt,nested,sourceNested]
  | succ n IH=>
    rw [H_succ]
    have R:alt 2 (n+1)=alt 2 n+chi n/(pos n)^2:=by simp [alt,sum_range_succ]
    have N:nested (n+1)=nested n+chi n*H (n+1)/(pos n)^2:=by simp [nested,sum_range_succ]
    have S:sourceNested (n+1)=sourceNested n+alt 2 (n+1)/pos n:=by simp [sourceNested,sum_range_succ]
    have C:alt 3 (n+1)=alt 3 n+chi n/(pos n)^3:=by simp [alt,sum_range_succ]
    rw [N,S,C,H_succ,R]
    linear_combination (norm := skip) IH
    field_simp [(pos_pos n).ne'] <;>ring

theorem raw_normalization(n:ℕ):gammaTwo n= -2*Qhat n-(8/3)*H n:=by
  unfold gammaTwo Qhat
  linear_combination -32*finite_stuffle n

def sourceRaw(a:ℝ)(n:ℕ):ℝ:= -4*a*H n+a^2*Qhat n

theorem scheme_exact_remainder(a:ℝ)(n:ℕ):
    -2*sourceRaw (a-a^2/3) n-(8*a*H n+a^2*gammaTwo n)=
      (4/3*a^3-2/9*a^4)*Qhat n:=by
  rw [raw_normalization]
  unfold sourceRaw
  ring

theorem actual_konishi (g:ℝ):gammaThroughTwo g 2=12*g^2-48*g^4:=by
  norm_num [gammaThroughTwo,gammaTwo,hsum,alt,nested,H,pos,chi,Finset.sum_range_succ]
  <;>ring

theorem evenSpinAtTop:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
  exact tendsto_atTop_mono (fun n=>by change n≤2*n;omega) tendsto_id

theorem cubic_limit:Tendsto (fun n:ℕ=>hsum 3 (2*n)) atTop (𝓝 (Z 3)):=
  (powers_summable (p:=3) (by decide)).hasSum.tendsto_sum_nat.comp evenSpinAtTop

theorem alt_cubic_limit:Tendsto (fun n:ℕ=>alt 3 (2*n)) atTop (𝓝 (-(3/4)*Z 3)):=by
  have H:=chi_cube_summable.hasSum.tendsto_sum_nat
  rw [alternating_cube] at H
  apply (H.comp evenSpinAtTop).congr
  intro n
  unfold alt cube
  apply sum_congr rfl
  intro k _
  ring

theorem nested_limit:Tendsto (fun n:ℕ=>nested (2*n)) atTop (𝓝 (-(5/8)*Z 3)):=by
  have H:=chi_R_summable.hasSum.tendsto_sum_nat
  rw [alternating_harmonic] at H
  apply (H.comp evenSpinAtTop).congr
  intro n
  unfold nested R
  apply sum_congr rfl
  intro k _
  ring

theorem gauge_virtual_limit:Tendsto (fun n:ℕ=>gammaTwo (2*n)+16*Z 2*H (2*n))
    atTop (𝓝 (-24*Z 3)):=by
  have K:=(((cubic_limit.add alt_cubic_limit).sub (nested_limit.const_mul 2)).add
    enhanced_tail).const_mul (-16)
  rw [show (-16:ℝ)*(Z 3 + -(3/4)*Z 3-2*(-(5/8)*Z 3)+0)= -24*Z 3 by ring] at K
  apply K.congr
  intro n
  unfold gammaTwo
  rw [even_spin_projection]
  ring

theorem scaling_virtual_pair (g:ℝ):
    scalingThroughTwo g=8*g^2-(8*π^2/3)*g^4∧
    Tendsto (fun n:ℕ=>gammaThroughTwo g (2*n)-
      scalingThroughTwo g*(Real.log ((2*n:ℕ):ℝ)+Real.eulerMascheroniConstant))
      atTop (𝓝 (-24*Z 3*g^4)):=by
  constructor
  · unfold scalingThroughTwo;rw [basel];ring
  · have HL:=H_log_limit.comp evenSpinAtTop
    have K:=(HL.sub_const Real.eulerMascheroniConstant).const_mul (scalingThroughTwo g)
    rw [sub_self,mul_zero] at K
    have V:=((gauge_virtual_limit.const_mul (g^4)).add K)
    rw [add_zero,show g^4*(-24*Z 3)= -24*Z 3*g^4 by ring] at V
    apply V.congr
    intro n
    change g^4*(gammaTwo (2*n)+16*Z 2*H (2*n))+
      scalingThroughTwo g*(H (2*n)-Real.log ((2*n:ℕ):ℝ)-Real.eulerMascheroniConstant)=_
    unfold gammaThroughTwo scalingThroughTwo
    ring

end AdS5CFT4.Perturbative.TwistTwo
#print axioms AdS5CFT4.Perturbative.TwistTwo.scaling_virtual_pair
