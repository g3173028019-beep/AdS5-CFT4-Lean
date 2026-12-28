import AdS5CFT4.Perturbative.SMTColorCurrent
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Finite mode cutoff K, with the nonnegative chiral
momenta of the near-BPS scalar. The physical q_l contracts a
mode n+l down to n. Its actual one-particle shift has
A_l†A_l equal to the projector onto occupied input modes
>=l, including the exact truncated upper boundary. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Matrix Finset MvPolynomial
open AdS5CFT4.Protected.Gaussian
open BargmannTransport
open scoped Kronecker ComplexConjugate

def modeShift(K l:ℕ):Matrix (Fin (K+1)) (Fin (K+1)) ℂ:=
  fun u v=>if v.val=u.val+l then 1 else 0

def modeProject(K l:ℕ):Matrix (Fin (K+1)) (Fin (K+1)) ℂ:=
  fun u v=>if u=v∧l≤u.val then 1 else 0

theorem shift_projection(K l:ℕ):
    (modeShift K l)ᴴ*(modeShift K l)=modeProject K l:=by
  ext u v
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,modeShift,modeProject]
  by_cases h:u=v
  · subst v
    by_cases H:l≤u.val
    · let w:Fin (K+1):=⟨u.val-l,by omega⟩
      have W:u.val=w.val+l:=by dsimp [w];omega
      rw [Finset.sum_eq_single w]
      · simp [W,H]
      · intro x _ hx
        have E:u.val≠x.val+l:=by
          intro Q
          apply hx
          apply Fin.ext
          dsimp [w]
          omega
        simp [E]
      · simp
    · have E(x:Fin (K+1)):u.val≠x.val+l:=by omega
      simp [E,H]
  · have E(x:Fin (K+1)):¬(u.val=x.val+l∧v.val=x.val+l):=by
      intro ⟨U,V⟩
      exact h (Fin.ext (U.trans V.symm))
    rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x _
      by_cases U:u.val=x.val+l
      · have V:¬v.val=x.val+l:=fun H=>E x ⟨U,H⟩
        simp [U,V]
      · simp [U]

variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev ModeColor(K:ℕ)(ι:Type*):=Fin (K+1)×(ι×ι)

def chargeCoeff(K l:ℕ)(i j:ι):Matrix (ModeColor K ι) (ModeColor K ι) ℂ:=
  modeShift K l ⊗ₖ adColor i j

def current(K l:ℕ)(i j:ι)(p:P (ModeColor K ι)):P (ModeColor K ι):=
  lift1 (chargeCoeff K l i j) p

def currentAdj(K l:ℕ)(i j:ι)(p:P (ModeColor K ι)):P (ModeColor K ι):=
  lift1 (chargeCoeff K l i j)ᴴ p

def interactionBlock(K l:ℕ)(p:P (ModeColor K ι)):P (ModeColor K ι):=
  ∑i:ι,∑j:ι,currentAdj K l i j (current K l i j p)

def normalBlock(K l:ℕ)(p:P (ModeColor K ι)):P (ModeColor K ι):=
  ∑i:ι,∑j:ι,lift2 (chargeCoeff K l i j)ᴴ (chargeCoeff K l i j) p

theorem physical_block_pair(K l:ℕ)(p:P (ModeColor K ι)):
    inner p (interactionBlock K l p)=∑i:ι,∑j:ι,inner (current K l i j p) (current K l i j p):=by
  unfold interactionBlock currentAdj current
  simp_rw [inner_sum_right,lift_positive]

theorem physical_block_positive(K l:ℕ)(p:P (ModeColor K ι)):
    0≤(inner p (interactionBlock K l p)).re:=by
  rw [physical_block_pair]
  simp only [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [inner_norm,Complex.ofReal_re]
  positivity

theorem measured_shift_Casimir(K l:ℕ):
    (∑i:ι,∑j:ι,(chargeCoeff K l i j)ᴴ*(chargeCoeff K l i j))=
      modeProject K l ⊗ₖ colorCasimir (ι:=ι):=by
  unfold chargeCoeff
  simp_rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,shift_projection]
  ext r s
  simp only [Matrix.sum_apply]
  change (∑i:ι,∑j:ι,modeProject K l r.1 s.1*((adColor i j)ᴴ*(adColor i j)) r.2 s.2)=
    modeProject K l r.1 s.1*colorCasimir (ι:=ι) r.2 s.2
  simp_rw [←Finset.mul_sum]
  have H:=congrArg (fun M:Matrix (ι×ι) (ι×ι) ℂ=>M r.2 s.2) (measured_color_casimir (ι:=ι))
  simp only [Matrix.sum_apply] at H
  rw [H]

/-- Normal ordering of the actual finite-color mode current,
with one-body correction carrying the exact center subtraction. -/
theorem true_normal_block(K l:ℕ)(p:P (ModeColor K ι)):
    interactionBlock K l p=normalBlock K l p+
      lift1 (modeProject K l ⊗ₖ colorCasimir (ι:=ι)) p:=by
  unfold interactionBlock currentAdj current normalBlock
  simp_rw [exact_lift_product,Finset.sum_add_distrib]
  congr 1
  simp_rw [←lift1_sum]
  rw [measured_shift_Casimir]

#print axioms shift_projection
#print axioms physical_block_positive
#print axioms true_normal_block
end AdS5CFT4.Perturbative.SMT
