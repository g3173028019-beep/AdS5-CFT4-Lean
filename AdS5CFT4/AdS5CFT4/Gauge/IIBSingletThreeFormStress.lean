import AdS5CFT4.Gauge.IIBProductGeometry
/-! SO(6)-singlet purely external three-form. This is the actual raw
index contraction H_{MPQ}H_N{}^{PQ}; the full norm is an ordered
three-index contraction (no implicit 1/3! factor). Its trace-reversed
IIB source includes the true isotropic internal term even though
every internal component of H itself vanishes. Canonical equations
are Liu–McPeak arXiv:1905.06861 Appendix A, especially (A4):
R_MN contribution (e^(-φ)H_MPQ H_N^PQ+e^φ F_MPQ F_N^PQ)/4
−g_MN (e^(-φ) H²+e^φ F²)/48, F=dC₂−χH. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBProduct (I J M MM block block_inverse)

abbrev Form3(ι:Type*):=ι→ι→ι→ℝ

def lift3(H:Form3 I):Form3 J
  | .inl i,.inl j,.inl k=>H i j k
  | _,_,_=>0

def twoRaise {ι:Type*}[Fintype ι][DecidableEq ι](G:Matrix ι ι ℝ)(H:Form3 ι)(j p q:ι):ℝ:=
  ∑r:ι,∑s:ι,G⁻¹ p r*G⁻¹ q s*H j r s
def contraction {ι:Type*}[Fintype ι][DecidableEq ι](G:Matrix ι ι ℝ)(H F:Form3 ι)(i j:ι):ℝ:=
  ∑p:ι,∑q:ι,H i p q*twoRaise G F j p q
def fullNorm {ι:Type*}[Fintype ι][DecidableEq ι](G:Matrix ι ι ℝ)(H F:Form3 ι):ℝ:=
  ∑i:ι,∑j:ι,G⁻¹ i j*contraction G H F i j

theorem twoRaise_external {g s:M}(hg:g.det≠0)(hs:s.det≠0)(H:Form3 I)(j p q:I):
    twoRaise (block g s) (lift3 H) (.inl j) (.inl p) (.inl q)=twoRaise g H j p q:=by
  rw [twoRaise,block_inverse hg hs]
  simp [Fintype.sum_sum_type,block,lift3,twoRaise]

theorem twoRaise_internal {g s:M}(H:Form3 I)(j:I)(p q:J):
    twoRaise (block g s) (lift3 H) (.inr j) p q=0:=by simp [twoRaise,lift3]

theorem contraction_external {g s:M}(hg:g.det≠0)(hs:s.det≠0)
    (H F:Form3 I)(i j:I):
    contraction (block g s) (lift3 H) (lift3 F) (.inl i) (.inl j)=contraction g H F i j:=by
  unfold contraction
  simp [Fintype.sum_sum_type,lift3,twoRaise_external hg hs]

theorem contraction_left_internal (g s:M)(H F:Form3 I)(i:I)(j:J):
    contraction (block g s) (lift3 H) (lift3 F) (.inr i) j=0:=by simp [contraction,lift3]
theorem contraction_right_internal (g s:M)(H F:Form3 I)(i:J)(j:I):
    contraction (block g s) (lift3 H) (lift3 F) i (.inr j)=0:=by simp [contraction,twoRaise_internal]

theorem actual_external_norm {g s:M}(hg:g.det≠0)(hs:s.det≠0)(H F:Form3 I):
    fullNorm (block g s) (lift3 H) (lift3 F)=fullNorm g H F:=by
  unfold fullNorm
  rw [block_inverse hg hs]
  simp [Fintype.sum_sum_type,block,contraction_external hg hs,contraction_left_internal,contraction_right_internal]

def weightedNorm {ι:Type*}[Fintype ι][DecidableEq ι](G:Matrix ι ι ℝ)(φ:ℝ)(H F:Form3 ι):ℝ:=
  exp (-φ)*fullNorm G H H+exp φ*fullNorm G F F
def traceReversed {ι:Type*}[Fintype ι][DecidableEq ι](G:Matrix ι ι ℝ)(φ:ℝ)(H F:Form3 ι)(i j:ι):ℝ:=
  (exp (-φ)*contraction G H H i j+exp φ*contraction G F F i j)/4-G i j*weightedNorm G φ H F/48

theorem actual_weighted_norm {g s:M}(hg:g.det≠0)(hs:s.det≠0)(φ:ℝ)(H F:Form3 I):
    weightedNorm (block g s) φ (lift3 H) (lift3 F)=weightedNorm g φ H F:=by
  simp [weightedNorm,actual_external_norm hg hs]

theorem actual_stress_split {g s:M}(hg:g.det≠0)(hs:s.det≠0)(φ:ℝ)(H F:Form3 I):
    (fun i j=>traceReversed (block g s) φ (lift3 H) (lift3 F) i j)=
      block (traceReversed g φ H F) (-(weightedNorm g φ H F/48)•s) :=by
  funext i j
  unfold traceReversed
  rw [actual_weighted_norm hg hs]
  cases i <;>cases j <;>simp [block,contraction_external hg hs,contraction_left_internal,
    contraction_right_internal,Matrix.smul_apply,smul_eq_mul]
  ring

def magneticPolarization(χ:ℝ)(H C:Form3 I):Form3 I:=fun i j k=>C i j k-χ*H i j k

theorem modified_RR_lift(χ:ℝ)(H C:Form3 I)(i j k:J):
    lift3 (magneticPolarization χ H C) i j k=lift3 C i j k-χ*lift3 H i j k:=by
  cases i <;>cases j <;>cases k <;>simp [lift3,magneticPolarization]

#print axioms actual_external_norm
#print axioms actual_stress_split
#print axioms modified_RR_lift
end AdS5CFT4.Gauge.IIBProduct.ThreeForm
