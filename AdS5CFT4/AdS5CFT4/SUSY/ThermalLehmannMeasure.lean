import AdS5CFT4.SUSY.RadialSpectralFiberSum
import Mathlib.Analysis.Complex.Exponential

/-! Finite-coupling cylinder thermal Lehmann data.
Physical input: a complete orthonormal energy-state
enumeration, actual Hermitian (regulated/smeared) source
matrix elements, beta>0, partition and reference thermal
quadratic trace finite. No free theory or truncation.
The normalized positive spectral gaps and detailed
balance are derived from those actual matrix elements,
not postulated as a spectral model. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology ComplexConjugate

abbrev Pair:=ℕ×ℕ

structure Data where
  energy:ℕ→ℝ
  nonnegative:∀n,0≤energy n
  beta:ℝ
  beta_pos:0<beta
  matrixElement:Pair→ℂ
  hermitian:∀p,matrixElement p=conj (matrixElement p.swap)
  finiteZ:Summable (fun n=>exp (-beta*energy n))
  finiteReference:Summable (fun p=>exp (-beta*energy p.1)*‖matrixElement p‖^2)

def partition(d:Data):ℝ:=∑'n,exp (-d.beta*d.energy n)

lemma partition_pos(d:Data):0<partition d:=
  (exp_pos (-d.beta*d.energy 0)).trans_le
    (d.finiteZ.le_tsum 0 (fun _ _=>(exp_pos _).le))

def gap(d:Data)(p:Pair):ℝ:=d.energy p.2-d.energy p.1

lemma gap_swap(d:Data)(p:Pair):gap d p.swap= -gap d p:=by
  unfold gap
  simp

def strength(d:Data)(p:Pair):ℝ:=‖d.matrixElement p‖^2

lemma strength_swap(d:Data)(p:Pair):strength d p.swap=strength d p:=by
  unfold strength
  rw [d.hermitian p,Complex.norm_conj]

def weight(d:Data)(p:Pair):ℝ:=
  exp (-d.beta*d.energy p.1)*strength d p/partition d

lemma weight_nonneg(d:Data)(p:Pair):0≤weight d p:=by
  unfold weight strength
  positivity [partition_pos d]

theorem actual_weight_summable(d:Data):Summable (weight d):=d.finiteReference.div_const _

lemma swapWeight_summable(d:Data):Summable (fun p:Pair=>weight d p.swap):=
  (Equiv.prodComm ℕ ℕ).summable_iff.mpr (actual_weight_summable d)

theorem actual_weight_balance(d:Data)(p:Pair):
    weight d p.swap=exp (-d.beta*gap d p)*weight d p:=by
  unfold weight gap
  rw [strength_swap]
  change exp (-d.beta*d.energy p.2)*strength d p/partition d=
    exp (-d.beta*(d.energy p.2-d.energy p.1))*
      (exp (-d.beta*d.energy p.1)*strength d p/partition d)
  rw [←mul_div_assoc,←mul_assoc,←exp_add]
  congr 3
  ring

def GapFiber(d:Data)(ω:ℝ):Type:={p:Pair // gap d p=ω}

def spectralMass(d:Data)(ω:ℝ):ℝ:=∑'p:GapFiber d ω,weight d p.val

theorem actual_spectral_mass(d:Data):Summable (spectralMass d) ∧
    (∑'ω,spectralMass d ω)=∑'p,weight d p:=
  RadialSpectralInverse.group_sum (gap d) (weight d) (actual_weight_summable d) (weight_nonneg d)

lemma spectral_nonneg(d:Data)(ω:ℝ):0≤spectralMass d ω:=tsum_nonneg (fun p=>weight_nonneg d p.val)

def gapFiberSwap(d:Data)(ω:ℝ):GapFiber d ω≃GapFiber d (-ω) where
  toFun p:=⟨p.val.swap,by rw [gap_swap,p.property]⟩
  invFun p:=⟨p.val.swap,by rw [gap_swap,p.property,neg_neg]⟩
  left_inv p:=by apply Subtype.ext;change p.val.swap.swap=p.val;exact Prod.swap_swap _
  right_inv p:=by apply Subtype.ext;change p.val.swap.swap=p.val;exact Prod.swap_swap _

theorem actual_detailed_balance(d:Data)(ω:ℝ):
    spectralMass d (-ω)=exp (-d.beta*ω)*spectralMass d ω:=by
  unfold spectralMass
  rw [←(gapFiberSwap d ω).tsum_eq,←tsum_mul_left]
  apply tsum_congr
  intro p
  change weight d p.val.swap=_
  rw [actual_weight_balance,p.property]

#print axioms actual_weight_summable
#print axioms actual_weight_balance
#print axioms actual_spectral_mass
#print axioms actual_detailed_balance
end AdS5CFT4.SUSY.ThermalLehmann
