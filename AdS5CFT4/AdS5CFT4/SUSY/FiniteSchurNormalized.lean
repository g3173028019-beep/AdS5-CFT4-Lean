import AdS5CFT4.SUSY.FiniteSchurPacket
import Mathlib.Analysis.Real.Sqrt
/-! Physical normalization in the orthonormal seed/complement
frame, sharp interior tail estimate, and unique simple eigenvalue
inside the certified window. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def tailSq(c:I→ℝ)(b:I→ℂ)(x:ℝ):ℝ:=∑i,Complex.normSq (rootVec c b x (some i))
lemma tailSq_nonneg(c:I→ℝ)(b:I→ℂ)(x:ℝ):0≤tailSq c b x:=Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
def normVecSq(v:Option I→ℂ):ℝ:=∑i,Complex.normSq (v i)
def normalized(c:I→ℝ)(b:I→ℂ)(x:ℝ):Option I→ℂ:=
  ((Real.sqrt (1+tailSq c b x):ℂ)⁻¹) • rootVec c b x

lemma rootVec_norm(c:I→ℝ)(b:I→ℂ)(x:ℝ):
    normVecSq (rootVec c b x)=1+tailSq c b x:=by
  simp [normVecSq,Fintype.sum_option,rootVec,tailSq]
lemma tailSq_bound(a g x:ℝ)(hg:0<g)(c:I→ℝ)(b:I→ℂ)
    (hc:∀i,g≤|a-c i|)(hB:∑i,couplingWeight b i≤g^2/16)
    (hx:x∈window a g)(hfix:x=secular a c (couplingWeight b) x):
    tailSq c b x≤4/49:=by
  have H:=actual_root_interior a g x hg c (couplingWeight b) hc (fun i=>Complex.normSq_nonneg _) hB hx hfix
  have J(i:I):7*g/8≤|x-c i|:=by
    have E:=abs_sub_le a x (c i)
    rw [abs_sub_comm a x] at E
    linarith [hc i]
  calc
    _≤∑i,couplingWeight b i/(7*g/8)^2:=by
      apply Finset.sum_le_sum
      intro i _
      unfold rootVec couplingWeight
      rw [Complex.normSq_div,←Complex.ofReal_sub,Complex.normSq_ofReal,←pow_two]
      apply div_le_div_of_nonneg_left (Complex.normSq_nonneg _) (by positivity)
      rw [←sq_abs (x-c i)]
      exact pow_le_pow_left₀ (by positivity) (J i) _
    _=(∑i,couplingWeight b i)/(7*g/8)^2:=(Finset.sum_div _ _ _).symm
    _≤_:=by rw [div_le_iff₀ (by positivity :0<(7*g/8)^2)];nlinarith

lemma normalization_factor(c:I→ℝ)(b:I→ℂ)(x:ℝ):
    Complex.normSq ((Real.sqrt (1+tailSq c b x):ℂ)⁻¹)=(1+tailSq c b x)⁻¹:=by
  rw [Complex.normSq_inv,Complex.normSq_ofReal,←pow_two,Real.sq_sqrt (by linarith [tailSq_nonneg c b x])]
theorem actual_normalized_norm(c:I→ℝ)(b:I→ℂ)(x:ℝ):normVecSq (normalized c b x)=1:=by
  unfold normVecSq normalized
  simp only [Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,normalization_factor,←Finset.mul_sum]
  change (1+tailSq c b x)⁻¹ * normVecSq (rootVec c b x)=1
  rw [rootVec_norm,inv_mul_cancel₀ (by linarith [tailSq_nonneg c b x])]
theorem actual_seed_weight(c:I→ℝ)(b:I→ℂ)(x:ℝ):
    Complex.normSq (normalized c b x none)=(1+tailSq c b x)⁻¹:=by
  simp only [normalized,Pi.smul_apply,smul_eq_mul,rootVec,mul_one,normalization_factor]
theorem actual_seed_overlap_bound(a g x:ℝ)(hg:0<g)(c:I→ℝ)(b:I→ℂ)
    (hc:∀i,g≤|a-c i|)(hB:∑i,couplingWeight b i≤g^2/16)
    (hx:x∈window a g)(hfix:x=secular a c (couplingWeight b) x):
    49/53≤Complex.normSq (normalized c b x none):=by
  rw [actual_seed_weight]
  have H:=tailSq_bound a g x hg c b hc hB hx hfix
  have J:0<1+tailSq c b x:=by linarith [tailSq_nonneg c b x]
  rw [inv_eq_one_div,le_div_iff₀ J]
  linarith

theorem actual_normalized_eigen(a g x:ℝ)(hg:0<g)(c:I→ℝ)(b:I→ℂ)
    (hc:∀i,g≤|a-c i|)(hx:x∈window a g)(hfix:x=secular a c (couplingWeight b) x):
    packet a c b *ᵥ normalized c b x=(x:ℂ) • normalized c b x:=by
  unfold normalized
  rw [Matrix.mulVec_smul,actual_rootVec_eigen a g x hg c b hc hx hfix,smul_comm]

theorem actual_isolated_hermitian_packet(a g:ℝ)(hg:0<g)(c:I→ℝ)(b:I→ℂ)
    (hc:∀i,g≤|a-c i|)(hB:∑i,couplingWeight b i≤g^2/16):
    ∃x:ℝ,x∈window a g∧|x-a|≤g/8∧normVecSq (normalized c b x)=1∧
      packet a c b *ᵥ normalized c b x=(x:ℂ) • normalized c b x∧
      49/53≤Complex.normSq (normalized c b x none)∧
      ∀y:ℝ,y∈window a g→∀v:Option I→ℂ,v≠0→packet a c b *ᵥ v=(y:ℂ) • v→
        y=x∧v=v none • rootVec c b x:=by
  obtain ⟨x,⟨hx,hfix⟩,huniq⟩:=actual_unique_secular_root a g hg c (couplingWeight b) hc
    (fun i=>Complex.normSq_nonneg _) hB
  refine ⟨x,hx,actual_root_interior a g x hg c _ hc (fun i=>Complex.normSq_nonneg _) hB hx hfix,
    actual_normalized_norm c b x,actual_normalized_eigen a g x hg c b hc hx hfix,
    actual_seed_overlap_bound a g x hg c b hc hB hx hfix,?_⟩
  intro y hy v hv he
  have E:y=x:=huniq y ⟨hy,actual_packet_eigenvalue_secular a g y hg c b hc hy v hv he⟩
  subst y
  exact ⟨rfl,actual_packet_eigenvector_is_seed_multiple a g x hg c b hc hx v he⟩

#print axioms tailSq_bound
#print axioms actual_seed_overlap_bound
#print axioms actual_isolated_hermitian_packet
end AdS5CFT4.SUSY.FiniteSchur
