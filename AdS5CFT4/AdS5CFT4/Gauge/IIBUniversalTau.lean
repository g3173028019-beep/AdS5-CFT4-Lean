import AdS5CFT4.Gauge.IIBUniversalEinstein
import AdS5CFT4.Gauge.IIBScalarProduct
/-! General x-dependent external axion--dilaton consistency of the
universal product truncation, constant internal sphere and self-dual
F5, vanishing complex three-form. The Einstein-frame IIB scalar
stress and scalar equations are the standard physical inputs.
Their actual coordinate Hessians and tensor frame contractions
split without assuming a special profile or solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Matrix Real Filter Set
open scoped Topology BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

def tauStress(φ χ:X→ℝ)(x:X):M:=
  fun i j=>(gradPart φ x i*gradPart φ x j+Real.exp (2*φ x)*gradPart χ x i*gradPart χ x j)/2

def tenTauStress(φ χ:X→ℝ)(x:XX):MM:=
  fun i j=>(productGrad φ x i*productGrad φ x j+Real.exp (2*φ x.1)*productGrad χ x i*productGrad χ x j)/2

theorem actual_tau_source_split(φ χ:X→ℝ)(x:XX):tenTauStress φ χ x=block (tauStress φ χ x.1) 0:=by
  ext i j
  unfold tenTauStress
  simp_rw [actual_product_grad]
  cases i <;>cases j <;>simp [extendGrad,block,tauStress]

def frameTauStress(φ χ:X→ℝ)(x:XX)(E F:M):MM:=
  fun i j=>∑k:J,∑l:J,block E F k i*tenTauStress φ χ x k l*block E F l j

theorem actual_tau_frame_source(φ χ:X→ℝ)(x:XX)(E F:M):
    frameTauStress φ χ x E F=block (pull E (tauStress φ χ x.1)) 0:=by
  ext i j
  unfold frameTauStress
  rw [actual_tau_source_split]
  simp_rw [Fintype.sum_sum_type]
  cases i <;>cases j <;>simp [block,pull_apply]

def externalEinsteinTau(A:Patch)(x:X)(L:ℝ)(φ χ:X→ℝ):Prop:=
  Matrix.of (ricci A x)=(-(4/L^2):ℝ)•A.g x+tauStress φ χ x

def tenEinsteinTau(A B:Patch)(x:XX)(E F:M)(L:ℝ)(φ χ:X→ℝ):Prop:=
  ∀i j:J,frameProductRicci A B x E F i j=
    RRstress (4/L) (join i) (join j)+frameTauStress φ χ x E F i j

theorem pull_add(E P Q:M):pull E (P+Q)=pull E P+pull E Q:=by
  simp only [pull,mul_add,add_mul]

theorem ten_tau_einstein_iff(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    (E:OrientedFrame (A.g x.1) flat5)(F:OrientedFrame (B.g x.2) 1)
    {L:ℝ}(lp:0<L)(φ χ:X→ℝ):
    tenEinsteinTau A B x E.E F.E L φ χ ↔
      externalEinsteinTau A x.1 L φ χ ∧ internalEinstein B x.2 L:=by
  unfold tenEinsteinTau externalEinsteinTau internalEinstein
  have T:=actual_frame_split A B x ha hb E.E F.E
  have R:=actual_tau_frame_source φ χ x E.E F.E
  have H:pull E.E ((-(4/L^2):ℝ)•A.g x.1+tauStress φ χ x.1)=
      (-(4/L^2):ℝ)•(Matrix.of flat5)+pull E.E (tauStress φ χ x.1):=by rw [pull_add,pull_smul,E.isometry];rfl
  constructor
  · intro S
    refine ⟨pull_injective E.orient.ne' ?_,(einstein_iff_frame F _ _).mp ?_⟩
    · rw [H]
      ext i j
      have K:=S (.inl i) (.inl j)
      rw [T,R,physical_source_left lp] at K
      exact K
    · ext i j
      have K:=S (.inr i) (.inr j)
      rw [T,R,physical_source_right lp] at K
      simpa [block,Matrix.zero_apply] using K
  · rintro ⟨EA,EB⟩ i j
    rw [T,R]
    have V:pull E.E (ricci A x.1)=(-(4/L^2):ℝ)•(Matrix.of flat5)+pull E.E (tauStress φ χ x.1):=by
      change pull E.E (Matrix.of (ricci A x.1))=_
      rw [EA];exact H
    rw [V,EB,pull_smul,F.isometry]
    cases i with
    | inl i=>cases j with
      | inl j=>simp [block,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,physical_source_left lp]
      | inr j=>simp [block,(mixed_src (4/L) i j).1]
    | inr i=>cases j with
      | inl j=>simp [block,(mixed_src (4/L) j i).2]
      | inr j=>simp [block,Matrix.smul_apply,smul_eq_mul,physical_source_right lp]

def externalTauScalars(A:Patch)(x:X)(φ χ:X→ℝ):Prop:=
  laplace A φ x=Real.exp (2*φ x)*gradDot A χ χ x ∧
  laplace A χ x+2*gradDot A φ χ x=0

def tenTauScalars(A B:Patch)(x:XX)(φ χ:X→ℝ):Prop:=
  productLaplace A B φ x=Real.exp (2*φ x.1)*productGradDot A B χ χ x ∧
  productLaplace A B χ x+2*productGradDot A B φ χ x=0

theorem actual_tau_scalar_iff(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)(φ χ:X→ℝ):
    tenTauScalars A B x φ χ ↔ externalTauScalars A x.1 φ χ:=by
  unfold tenTauScalars externalTauScalars
  rw [actual_scalar_laplacian A B φ x ha hb,actual_scalar_laplacian A B χ x ha hb,
    actual_gradient_dot A B χ χ x ha hb,actual_gradient_dot A B φ χ x ha hb]

theorem universal_tau_product(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    (E:OrientedFrame (A.g x.1) flat5)(F:OrientedFrame (B.g x.2) 1){L:ℝ}(lp:0<L)
    (sphere:internalEinstein B x.2 L)(φ χ:X→ℝ)
    (dA:∀i j,DifferentiableAt ℝ (fun y=>A.g y i j) x.1)
    (dB:∀i j,DifferentiableAt ℝ (fun y=>B.g y i j) x.2):
    ((tenEinsteinTau A B x E.E F.E L φ χ ∧ tenTauScalars A B x φ χ) ↔
      (externalEinsteinTau A x.1 L φ χ ∧ externalTauScalars A x.1 φ χ)) ∧
    HodgePair (F5 (4/L)) (F5 (4/L)) ∧
    extDeriv (actualF5 A B (4/L)) x=0 ∧
    actualF5 A B (4/L) x (leftVec E.E)=-(4/L) ∧
    actualF5 A B (4/L) x (rightVec F.E)=4/L:=by
  refine ⟨?_,star_selfdual _,actual_F5_closed A B x ha hb dA dB _,
    actual_F5_on_left A B x E _,actual_F5_on_right A B x F _⟩
  rw [ten_tau_einstein_iff A B x ha hb E F lp,actual_tau_scalar_iff A B x ha hb]
  simp [sphere]

#print axioms actual_tau_source_split
#print axioms ten_tau_einstein_iff
#print axioms actual_tau_scalar_iff
#print axioms universal_tau_product
end AdS5CFT4.Gauge.IIBProduct
